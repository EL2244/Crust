import Refine.GyreHelped.Proof.Game
import Refine.GyreHelped.Witness
import Fips204.Proof.Derived.Values
/-! # Paths through the game on the code

`All Q p` says that every result that `p` can give meets `Q`, and `Can a p` that `p` can give `a`. The steps below run a hand-off
and round 1 of an honest holder in `holders`. -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

def All {α : Type} (Q : α → Prop) (p : Pg α) : Prop := ∀ a ∈ (Env.closed.law p).support, Q a
theorem All.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : All Q (Pure.pure a) := by
  intro b hb; rw [Env.law_pure, PMF.support_pure] at hb; exact hb ▸ h
theorem All.bind {α β : Type} {Q : α → Prop} {Q' : β → Prop} {p : Pg α} {f : α → Pg β} (h : All Q p) (h' : ∀ a, Q a → All Q' (f a)) :
    All Q' (p >>= f) := by
  intro b hb; rw [law_seq, PMF.mem_support_bind_iff] at hb
  obtain ⟨a, ha, hb⟩ := hb; exact h' a (h a ha) b hb
theorem All.any {α : Type} (p : Pg α) : All (fun _ => True) p := fun _ _ => trivial
theorem All.then {α β : Type} {Q' : β → Prop} {p : Pg α} {f : α → Pg β} (h' : ∀ a, All Q' (f a)) : All Q' (p >>= f) :=
  (All.any p).bind fun a _ => h' a
theorem All.mono {α : Type} {Q Q' : α → Prop} {p : Pg α} (h : All Q p) (i : ∀ a, Q a → Q' a) : All Q' p := fun a ha => i a (h a ha)

def Can {α : Type} (a : α) (p : Pg α) : Prop := a ∈ (Env.closed.law p).support
theorem Can.pure {α : Type} {a b : α} (h : a = b) : Can a (Pure.pure b) := by rw [Can, Env.law_pure, PMF.support_pure]; exact h
theorem Can.bind {α β : Type} {p : Pg α} {f : α → Pg β} {a b} (h : Can a p) (h' : Can b (f a)) : Can b (p >>= f) := by
  rw [Can, law_seq, PMF.mem_support_bind_iff]; exact ⟨a, h, h'⟩
theorem Can.sample {α : Type} {l : PMF α} {a} (h : a ∈ l.support) : Can a (sample l) := by rwa [Can, Env.law_sample]
theorem Can.some {α β : Type} {l : PMF α} {f : α → Pg β} {b} (h : ∀ a, Can b (f a)) : Can b (Common.sample l >>= f) := by
  obtain ⟨a, ha⟩ := l.support_nonempty
  exact (Can.sample ha).bind (h a)
theorem in_box {n : ℕ} {v : Vec n ℤ} (h : size v ≤ 4) : v ∈ (boxInt n (-4) 8).support := by
  rw [boxInt, PMF.monad_map_eq_map, PMF.support_map]
  have b (i) := size_le_iff.1 h i
  refine ⟨fun i => ⟨(v i + 4).toNat, by have := b i; omega⟩, PMF.mem_support_uniformOfFintype _, funext fun i => ?_⟩
  have := b i
  simp only; omega

open Fips204 in
theorem published : ∃ (k : Derived.Key) (m sig : Bytes), expandA ml65 Fips204.real Mldsa.used (ofFn k.rho) = some k.A ∧
    norm k.s1 ≤ 4 ∧ norm k.s2 ≤ 4 ∧ verifyInternal ml65 Fips204.real Mldsa.used k.pk m sig = some true ∧ Small m ∧ Small sig := by
  obtain ⟨pk, sk, s, e1, -, -, e2⟩ := Fips204.Witness.signs_published.2.1
  have le : Bound.least.Le Mldsa.used := by simp [Fips204.Bound.Le, Fips204.Bound.least, Mldsa.used]
  replace e1 := (Fips204.Main.monotone _ _ _ [] [] [] []).1 _ _ le _ e1
  replace e2 := (Fips204.Main.monotone _ _ pk _ s [] []).2.2.1 _ _ le _ e2
  obtain ⟨-, l, A, hA, n1, n2, -, e3, -⟩ := (Fips204.Main.correct ml65 Derived.stock65 Fips204.real Mldsa.used pk sk).1 _ e1
  have len : (skDecode ml65 sk).rho.length = 32 := by
    have : sk.length = 4032 := l.trans (by decide)
    simp only [skDecode, Fips204.part, List.length_take, List.length_drop, this]; rfl
  have fx : ofFn (fix 32 (skDecode ml65 sk).rho) = (skDecode ml65 sk).rho := ofFn_fix 32 _ len
  have v : verifyInternal ml65 Fips204.real Mldsa.used pk (integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ Witness.sign65.msg) s = some true := by
    simp only [Fips204.verify, List.length_nil] at e2
    simpa using e2
  refine ⟨⟨fix 32 (skDecode ml65 sk).rho, A, (skDecode ml65 sk).s1, (skDecode ml65 sk).s2⟩, _, s, by rw [fx]; exact hA, n1, n2,
    by rw [Derived.Key.pk, fx]; exact (show _ = pk from e3.symm) ▸ v, by unfold Small; decide +kernel, ?_⟩
  obtain ⟨-, ls, -⟩ := Mldsa.Verifier.verifyMu_needs v
  have : s.length = 3309 := ls.trans (by decide)
  unfold Small; omega

theorem passes (d t : Vec 6 Fq) (o : Out) (w1 : Vec 6 (ZMod 16)) :
    Passes d t (sampleInBall o) (w1, fun _ => ((4000000 : ℕ) : Fq), fun _ => ((4190208 : ℕ) : Fq)) := by
  have v1 : ((4000000 : ℕ) : Fq).val = 4000000 := ZMod.val_natCast_of_lt (by decide)
  have v2 : ((4190208 : ℕ) : Fq).val = 4190208 := ZMod.val_natCast_of_lt (by decide)
  have small (k) : |scale (sampleInBall o) (low t) k| ≤ 200704 := by
    have := size_le_iff.1 (size_ball o (low_size t)) k
    rw [Int.abs_eq_natAbs]; omega
  have w (k) : (w1 k).val < 16 := ZMod.val_lt _
  refine ⟨fun k => ?_, fun k => ?_, ?_, fun i => ?_⟩
  · simp only [v2, offset_eq, q]; split_ifs <;> omega
  · simp only [v2]; have := w k; omega
  · rw [Finset.filter_false_of_mem, card_empty]
    · omega
    · intro k _
      simp only [v2]; have := w k; have := abs_le.1 (small k); omega
  · simp only [v1, q]; omega

variable {P : Setting} {O : Oracles} {C : Finset (Fin P.N)} {K : Fin P.N → Fin 284 → F11} {key : Fin P.N → Fin P.N → Bytes}
  {p : gyre_helped.key.Public}

theorem turn_all {τ : Type} {st : State P.N} {j} {f} {known : Option τ} {prepare : τ → Pg (Oracles × State P.N)} {k}
    {step : Oracles → Except Abort Bytes × Signer P} {s' : Signer P} {Q : State P.N → Prop} (hj : j ∉ C) (hf : Runs O f step)
    (hk : known = some k) (hs : ∀ O', (∃ w, (step O').1 = .ok w) ∧ (step O').2 = s')
    (hp : All (fun r => r.1.digest = O.digest ∧ Q r.2) (prepare k)) :
    All (fun r => (∃ w, r.1 = .ok w) ∧ ∃ st' x, Q st' ∧ r.2 = { st' with signer := update st'.signer j x } ∧ IsSigner O x s')
      (turn O P C st j f known prepare) := by
  obtain ⟨r, x, h1, h2, h3⟩ := hf O rfl
  obtain ⟨⟨w, he⟩, -⟩ := hs O
  subst hk
  simp only [turn, if_neg hj, h1, Option.map_some, h2, he]
  refine hp.bind ?_
  rintro ⟨O', st'⟩ ⟨e1, e2⟩
  obtain ⟨r, x, h1, h2, h3⟩ := hf O' e1
  simp only [h1, Option.bind_some, h2]
  exact .pure ⟨(hs O').1, st', x, e2, rfl, (hs O').2 ▸ h3⟩

abbrev Host (O : Oracles) (P : Setting) (p : gyre_helped.key.Public) (C : Finset (Fin P.N)) (K : Fin P.N → Fin 284 → F11)
    (key : Fin P.N → Fin P.N → Bytes) :
    (x : W.Q ⊕ Ask P.N) → State P.N → Pg (Two W.R Ask.Reply x × State P.N) := holders (Q₀ := W.Q) (R₀ := W.R) (fun y => (call y : W.Prog _)) O P p C K key
def psi0 : Vec 5 Fq := fun _ => ((4000000 : ℕ) : Fq)
def psi1 : Vec 6 Fq := fun _ => ((4190208 : ℕ) : Fq)

/-- Holder j holds the one attempt of name id at the stage t, and no call has failed. -/
def At (O : Oracles) (j : Fin P.N) (id : Name) (t : Stage) (st : State P.N) : Prop :=
  st.failed = false ∧ (∃ y a, a.id = id ∧ IsSigner O (st.signer j) (⟨y, [], [(a, t)], 0⟩ : Signer P)) ∧
    ∃ r, st.logs = [r] ∧ r.id = id ∧ r.msg j = t.msg ∧ r.e j = t.reply

theorem place0 {y : HolderKey P} {a : Attempt P} {t} : (⟨y, [], [(a, t)], 0⟩ : Signer P).place a.id = 0 := by
  rw [Signer.place, List.findIdx_cons, decide_eq_true rfl, if_pos rfl]
theorem placeOf0 {r : Log P.N} : placeOf [r] r.id = 0 := by
  rw [placeOf, List.findIdx_cons, decide_eq_true rfl, if_pos rfl]

variable [Wide] (hp : IsPublic p P) {j : Fin P.N} (hj : j ∉ C) {id : Name} {st : State P.N}
include hp hj
theorem one {msg : Bytes} (hm : Small (request1 (id, msg))) (h : At O j id .held st) :
    All (fun r => (∃ w, r.1 = .ok w) ∧ At O j id (.first msg) r.2) (Host O P p C K key (.inr (.round1 j msg (request1 (id, msg)))) st) := by
  obtain ⟨h0, ⟨y, a, rfl, hx⟩, r, hl, hr, m1, m2⟩ := h
  have pl : placeOf [r] a.id = 0 := hr ▸ placeOf0
  have e1 : read request1 (request1 (a.id, msg)) = some (a.id, msg) := read_enc fun _ e => Witness.request1_injective e
  have hm' : Small msg := by simp only [Small, request1, List.length_append] at hm ⊢; omega
  simp only [Host, holders]
  refine (turn_all (k := (a.id, r)) (s' := ⟨y, [], [(a, .first msg)], 0⟩)
    (Q := fun s => s.failed = false ∧ ∃ r, s.logs = [r] ∧ r.id = a.id ∧ r.msg j = some msg ∧ r.e j = none) hj (runs_one hp hx hm hm')
    (by simp only [e1, Option.bind_eq_bind, Option.bind_some, hl, pl]; rfl)
    (fun O' => by rw [round1_ok e1 (by rw [place0]; rfl), place0]; exact ⟨⟨_, rfl⟩, rfl⟩) ?_).mono ?_
  · refine All.then fun ⟨u, tab⟩ => .pure ⟨rfl, h0, { r with msg := update r.msg j (some msg) }, ?_, hr, update_self _ _ _, m2⟩
    simp only [hl, pl]; rfl
  · rintro ⟨v, _⟩ ⟨w, st', x, ⟨q0, q1⟩, rfl, hx'⟩
    exact ⟨w, q0, ⟨y, a, rfl, by simpa only [update_self] using hx'⟩, q1⟩
omit hp in
theorem zero {f : Fin P.N → sign.Signer} (hf : ∀ i, ∃ y : HolderKey P, y.me = i ∧ IsSigner O (f i) ⟨y, [], [], 0⟩) {S : List (Fin P.N)}
    (hS : S.Nodup ∧ S.length = P.T) (mem : j ∈ S) (d named coord) :
    All (fun r => r.1 = true ∧ r.2.logs = [⟨id, S, fun _ => none, fun _ => none⟩] ∧ At O j id .held r.2) (Host O P p C K key (.inr (.handoff id d S named coord))
      ⟨f, [], fun _ => none, fun _ => none, fun _ => none, fun _ => none, false⟩) := by
  have c : Takes P.T ([] : List (Log P.N)) id S := ⟨hS.1, hS.2, by simp, by simp [Small]⟩
  simp only [Host, holders]
  rw [if_neg (not_not.2 c)]
  refine All.then fun xi => All.then fun u => All.then fun e => All.then fun sh => .pure ?_
  have step : ∀ i ∈ S.toFinset \ C, ∃ x' y, store P (f i) ⟨id, S, fun k => ((d k).val % 1024 : ℕ), sh i⟩ = some x' ∧
      IsSigner O x' (⟨y, [], [(⟨id, S, fun k => ((d k).val % 1024 : ℕ), sh i⟩, .held)], 0⟩ : Signer P) := fun i hi => by
    obtain ⟨y, e1, e2⟩ := hf i
    obtain ⟨x', e3, e4⟩ := store_spec (a := ⟨id, S, fun k => ((d k).val % 1024 : ℕ), sh i⟩) e2 (by simp [Small])
      ⟨hS.1, hS.2, fun c => by rw [val_low]; exact Nat.mod_lt _ (by decide)⟩ (by rw [show _ = i from e1]; exact List.mem_toFinset.1 (mem_sdiff.1 hi).1)
    exact ⟨x', y, e3, e4⟩
  have mj : j ∈ S.toFinset \ C := mem_sdiff.2 ⟨List.mem_toFinset.2 mem, hj⟩
  refine ⟨rfl, rfl, ?_, ?_, _, rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_or, decide_eq_false_iff_not, not_exists]
    intro i
    split_ifs with c
    · obtain ⟨x', y, e, -⟩ := step i c
      simp [e]
    · simp
  · obtain ⟨x', y, e, k⟩ := step j mj
    exact ⟨y, _, rfl, by simpa only [if_pos mj, e, Option.getD_some] using k⟩

end Refine.GyreHelped.Witness
