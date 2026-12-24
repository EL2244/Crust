import Refine.Serac.Proof.Joined.SimWide
import Refine.Serac.Proof.Joined.KeygenPlan
import Refine.NunatakCores.Proof.Batch.Safe.Joined.Start
import Refine.Serac.Proof.Profile.Facts
/-! # What a holder reads in key generation -/
noncomputable section
namespace Refine.Serac.Proof.Joined.KeyRun
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch.Proof.Safe
open Refine.NunatakCores (Given Disclosed)
open Refine.NunatakCores.Prep.Sound (Ok disclosed_there)
open serac.keygen (program.Layout compare.Tree)
open Refine.Serac.Keygen
open Turn
variable {α β γ : Type} {aes : Cipher} {r : run.Run} {x : Party} {w : Wire} {u : Public} {p : profile.Profile} {L : program.Layout}

theorem open_unmasked {P : Plan} {q} (h : StepOk P q) (k : (step P q).kind = .Open) : (step P q).mask = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := h
  rw [k] at S; exact S.1.1
theorem public_pos {P : Plan} {q ring k} (h : StepOk P q) (b : (step P q).public = some u) (i : IsShown P u.val ring k) : 0 < k := by
  obtain ⟨-, c, -, -, -, -, -, -, -, -, -, -, -, -, S, -⟩ := h
  exact ((S u b).1.2.2.1.symm.trans i.2.2.1) ▸ c
/-- What stands after round d is there. -/
structure Sees (r : run.Run) (x : Party) (d : ℕ) : Prop where
  runs : Batch.Runs r x
  plain : Plain x.plan
  drew : ∀ {w ring k}, Drew x.plan w ring k → ring ≠ .Bit → (x.mem.points w.val).There
  got : ∀ {w ring k t}, Got x.plan w ring k t → ring ≠ .Bit → t ≤ d → (x.mem.points w.val).There
  early : ∀ {w ring k}, Stays x.plan w ring k 0 → ring ≠ .Bit → 1 ≤ d → (x.mem.points w.val).There
  said : ∀ {u ring k t}, Said x.plan u ring k t → t ≤ d → (x.mem.publics u.val).There
theorem sees_now (h : Sim aes r x) : Sees r x x.done := by
  have all {w ring k t} (s : Stays x.plan w ring k t) (nb : ring ≠ .Bit) (du : Due x.plan x.done x.done w.val) : (x.mem.points w.val).There := by
    have := rounds_lt h.ok.W h.ok.plain
    have := h.ok.good.1.2.2.2
    have := read_other s.1.1 (s.1.2.1 ▸ nb)
    exact h.ok.at.1.points h.ok.prepares _ (free_of s.2.1) du (by omega)
  exact ⟨h.runs, h.ok.plain, fun s nb => all s.1 nb (.inr (.inr (s.2.imp fun _ => .imp fun _ => .inl))), fun s nb t => all s.1 nb (.inr (.inl ⟨s.2, s.1.2.1.2.1.trans t⟩)),
    fun s nb d => all s nb (.inl (s.2.1.2.1.trans_lt d)), fun s t => (disclosed_there h.ok s.1 (s.2.trans t)).2⟩
theorem sees_past (h : Past r x) (d : ℕ) : Sees r x d := by
  have P := h.good.1.1.plain
  have e := (h.extra.final (.inr h.passed)).1
  have all {w ring k t} (s : Stays x.plan w ring k t) (nb : ring ≠ .Bit) (du : (node x.plan w.val).ready.val ≤ x.done) :
      (x.mem.points w.val).There := h.lasting (.inr h.passed) _ s.2.2 (free_of s.2.1) (s.1.2.1 ▸ nb) du
  refine ⟨h.runs, P, fun s nb => all s.1 nb (s.1.2.1.2.1.trans (Nat.zero_le _)), fun s nb _ => all s.1 nb ?_,
    fun s nb _ => all s nb (s.2.1.2.1.trans (Nat.zero_le _)), fun ⟨⟨q, a, k, b⟩, _⟩ _ => ?_⟩
  · obtain ⟨z, hz, o, -⟩ := h.good.1.2.1.shown _ s.1.1.1 s.2
    obtain ⟨q, hq, rfl⟩ := exists_step hz
    rcases o with o | ⟨a, ha, e'⟩
    · obtain ⟨o, ho, e'⟩ := Option.map_eq_some_iff.1 o
      rw [← e', (out_facts (P.steps q hq) ho).2.2.2, e]
      exact (P.steps q hq).2.2.2.2.1
    · rw [← e', ((P.steps q hq).2.2.2.2.2.2.2.2.2.2.2.1.2 a ha).2.2.2.2.2.2, e]
      exact (P.steps q hq).2.2.2.2.1
  · have G := h.good.2
    rw [h.passed] at G
    refine G.publics q a.2.2.1 (e ▸ (P.steps q a.2.2.1).2.2.2.2.1) (fun c => ?_) _ b
    simp [open_unmasked (P.steps q a.2.2.1) k] at c
theorem said_small {P : Plan} (h : Plain P) {ring k t} (s : Said P u ring k t) : IsShown P u.val ring k ∧ 0 < k ∧ k < 2 ^ 32 := by
  obtain ⟨⟨q, a, -, b⟩, -⟩ := s
  exact ⟨a.1, public_pos (h.steps q a.2.2.1) b a.1, shown_small h a.1⟩

theorem Finds.two {a : Turn α} {g : α → Turn β} {f : β → Turn γ} {Q R} (h : Finds (a >>= g) r Q) (k : ∀ b, Q b → Finds (f b) r R) :
    Finds (a >>= fun d => g d >>= f) r R := by rw [← bind_assoc]; exact h.bind k
theorem Goes.two {a : Turn α} {g : α → Turn β} {f : β → Turn γ} {Q R} (s : Sim aes r x) (h : Finds (a >>= g) r Q) (k : ∀ b, Q b → Goes aes (f b) r x R) :
    Goes aes (a >>= fun d => g d >>= f) r x R := by rw [← bind_assoc]; exact .after h k s
theorem mapped {a : Turn α} {g : α → Turn (List β)} (φ : β → γ) {k} (h : Finds (a >>= g) r (·.length = k)) :
    Finds (a >>= fun d => (·.map φ) <$> g d) r (·.length = k) := by rw [← map_bind]; exact .map (h.mono fun _ e => by simpa using e)
section
variable {d k : ℕ} (S : Sees r x d)
include S
theorem pointP (i : IsWire x.plan w.val .P k) (t : (x.mem.points w.val).There) : Finds (point w >>= primes) r (·.length = k) :=
  read_finds (point_finds S.runs i) fun _ v => primes_finds v t (wire_small S.plain i).1 (wire_small S.plain i).2
theorem pointQ (i : IsWire x.plan w.val .Residue k) (t : (x.mem.points w.val).There) : Finds (point w >>= residues) r (·.length = k) :=
  read_finds (point_finds S.runs i) fun _ v => (residues_finds v t (wire_small S.plain i).2).mono fun _ a => a.1
theorem toldP {t} (s : Said x.plan u .P k t) (ht : t ≤ d) : Finds (told u >>= primes) r (·.length = k) :=
  read_finds (told_finds S.runs (said_small S.plain s).1) fun _ v => primes_finds v (S.said s ht) (said_small S.plain s).2.1 (said_small S.plain s).2.2
theorem toldQ {t} (s : Said x.plan u .Residue k t) (ht : t ≤ d) : Finds (told u >>= residues) r (·.length = k) :=
  read_finds (told_finds S.runs (said_small S.plain s).1) fun _ v => (residues_finds v (S.said s ht) (said_small S.plain s).2.2).mono fun _ a => a.1
theorem gotP {t} (s : Got x.plan w .P k t) (ht : t ≤ d) : Finds (point w >>= primes) r (·.length = k) := pointP S s.1.1 (S.got s (by simp) ht)
end

theorem lengths_finds {ns : List ℕ} {l : List α} {R : ℕ → α → Prop} {read : α → Turn (List β)} (F : List.Forall₂ R ns l)
    (h : ∀ n a, R n a → Finds (read a) r (·.length = n)) : Finds (l.mapM read) r fun out => out.flatten.length = ns.sum := by
  induction F with
  | nil => exact .pure rfl
  | cons a _ ih => rw [List.mapM_cons]; exact (h _ _ a).bind fun b hb => ih.bind fun _ e => .pure (by simp only [List.flatten_cons, List.length_append, hb, e, List.sum_cons])
theorem joined_finds {ns : List ℕ} {l : List α} {R : ℕ → α → Prop} {read : α → Turn (List β)} {count} (F : List.Forall₂ R ns l)
    (h : ∀ n a, R n a → Finds (read a) r (·.length = n)) (e : ns.sum = count) : Finds (joined l read count) r (·.length = count) :=
  Finds.bind (.map (lengths_finds F h)) (Q := (·.length = ns.sum)) fun _ a => .need (a.trans e) (.pure (a.trans e))
theorem joined_each {l : List α} {read : α → Turn (List β)} {k count} (h : ∀ a ∈ l, Finds (read a) r (·.length = k)) (e : l.length * k = count) :
    Finds (joined l read count) r (·.length = count) :=
  joined_finds (ns := l.map fun _ => k) (R := fun n a => n = k ∧ a ∈ l) (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ h => ⟨rfl, h⟩))
    (fun _ a b => b.1 ▸ h a b.2) (by simp [e])
theorem may_give (h : Sim aes r x) {P ring k t} (e : x.plan = P) (g : Given P w ring k t 0) (d : x.done ≤ t) : x.MayGive w.val ring k := by
  subst e; exact ⟨g.1.1, g.2, h.ok.until (g.1.2.1 ▸ d)⟩
theorem givesP (h : Sim aes r x) {y : List Fp} (m : x.MayGive w.val .P y.length) : Goes aes (givePrimes w y) r x fun _ _ => True :=
  (givePrimes_goes h m).mono fun _ _ _ _ => trivial
theorem inRuns_goes {P ring t} {ns : List ℕ} {l : List (Wire × Public)} (F : List.Forall₂ (Shows P ring t) ns l) {give : Wire → List β → Turn Unit}
    (g : ∀ {r x w v}, Sim aes r x → x.MayGive w.val ring v.length → Goes aes (give w v) r x fun _ _ => True) {all : List β}
    (h : Sim aes r x) (e : x.plan = P) (d : x.done ≤ t) (hl : all.length = ns.sum) : Goes aes (inRuns l all give) r x fun _ _ => True := by
  refine Goes.bind (Q := fun _ _ => True) ?_ fun _ _ _ s _ _ => .pure s trivial
  induction F generalizing r x all with
  | nil => exact .pure h trivial
  | @cons n a ns l s _ ih =>
    rw [List.foldlM_cons]
    refine Goes.bind (Q := fun v _ => v.length = ns.sum) ?_ fun v r' y s' la q => ih s' (la.plan.trans e) (la.done ▸ d) q
    rw [List.sum_cons] at hl
    refine .after (point_finds h.runs (e ▸ s.1.1.1)) (fun ⟨_, c⟩ ⟨ec, _⟩ => ?_) h
    cases ec
    refine .need (by omega) ((g h ?_).bind fun _ _ _ s' _ _ => .pure s' (by simp; omega))
    rw [List.length_take, min_eq_left (by omega)]
    exact may_give h e s.1 d

theorem runs_all : ∀ N ≤ 25, 3 ≤ N → ∀ n ∈ [2568, 3080, 1280, 1536], let l := (List.range N).map fun k => (k + 1) * n / N - k * n / N
    l.sum = n ∧ 1280 ∉ l := by decide +kernel
theorem runs_sum (h : Row p) {n} (hn : n ∈ [2568, 3080, 1280, 1536]) : (runs p n).sum = n ∧ 1280 ∉ runs p n :=
  runs_all _ h.sizes.2.2.2.2.2.2.1 (by have := h.sizes; omega) n hn
theorem picks_length {pick : ℕ → Option ℕ} {point : ℕ → α} {n l} (h : orElse .Test (((List.range n).mapM pick).map (·.map point)) = .ok l) : l.length = n := by
  cases e : (List.range n).mapM pick with
  | none => rw [e] at h; cases h
  | some v => rw [e] at h; cases h; simpa using NunatakCores.Prep.Sound.option_mapM_length e

end Refine.Serac.Proof.Joined.KeyRun
