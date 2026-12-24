import Gyre.Async.Quantum.Proof.Hashed.WitSpec
import Gyre.Async.Witness.Digests.Run
open Gyre.Async.Digests.Wit Common
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests.Wit Gyre.Async.JoinRun Gyre.Async.Base.Ctl Classical
namespace Fresh
variable {X B Q σ : Type} {R : Q → Type} [Zero B] {N : ℕ} {D : Link.Look X (Fin N × B) Q R σ} {o part w v}
def New (τ : X → Fin N × B) (l : List X) (n : ℕ) : Prop :=
  (∀ y ∈ l, (τ y).1.1 < n) ∧ ∀ y ∈ l, ∀ y' ∈ l, (τ y).1 = (τ y').1 → y = y'
variable (hD : D.Good o part w v)
include hD
theorem one {x s l n} (hx : ¬ o x) (hn : n + w ≤ N) {τ} (ok : D.Ok τ (· ∈ l) s) (h : New τ l n) : ∀ j ≤ w,
    ∃ τ', (∀ y ∈ l, τ' y = τ y) ∧ New τ' ((D.reads τ' x s).take j ++ l) (n + j) := by
  intro j hj
  induction j with
  | zero => exact ⟨τ, fun _ _ => rfl, h⟩
  | succ j ih =>
    obtain ⟨τ', e, k⟩ := ih (by omega)
    by_cases old : ∀ y ∈ (D.reads τ' x s)[j]?, y ∈ (D.reads τ' x s).take j ++ l
    · have sub : ∀ y ∈ (D.reads τ' x s).take (j + 1) ++ l, y ∈ (D.reads τ' x s).take j ++ l := fun y hy => by
        rw [List.take_add_one, List.mem_append, List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        exacts [List.mem_append_left _ hy, old y (Option.mem_toList.1 hy), List.mem_append_right _ hy]
      exact ⟨τ', e, fun y hy => (k.1 y (sub y hy)).trans (by omega), fun y hy y' hy' => k.2 y (sub y hy) y' (sub y' hy')⟩
    push Not at old
    obtain ⟨z, hz, new⟩ := old
    have same : ∀ y ∈ (D.reads τ' x s).take j ++ l, Function.update τ' z (⟨n + j, by omega⟩, 0) y = τ' y := fun y hy =>
      Function.update_of_ne (fun e : y = z => new (e ▸ hy)) _ _
    refine ⟨Function.update τ' z (⟨n + j, by omega⟩, 0), fun y hy => (same y (List.mem_append_right _ hy)).trans (e y hy), ?_⟩
    rw [hD.ord _ τ' _ x s j hx (hD.stay _ _ _ _ ok e) (fun y hy => same y (List.mem_append_right _ hy))
      fun y hy => same y (List.mem_append_left _ hy), List.take_add_one, Option.mem_def.1 hz]
    have split : ∀ y ∈ (D.reads τ' x s).take j ++ (some z).toList ++ l, y = z ∨ y ∈ (D.reads τ' x s).take j ++ l := by
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      tauto
    refine ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
    · rcases split y hy with rfl | hy
      · simp
      · rw [same y hy]; exact (k.1 y hy).trans (by omega)
    · rcases split y hy with e1 | hy <;> rcases split y' hy' with e2 | hy'
      · exact fun _ => e1.trans e2.symm
      · rw [same y' hy', e1, Function.update_self]; exact fun e => absurd (congrArg Fin.val e) (k.1 y' hy').ne'
      · rw [same y hy, e2, Function.update_self]; exact fun e => absurd (congrArg Fin.val e) (k.1 y hy).ne
      · rw [same y hy, same y' hy']; exact k.2 y hy y' hy'
theorem many (xs : List Q) (hx : ∀ x ∈ xs, ¬ o x) : ∀ s l n τ, n + w * xs.length ≤ N → D.Ok τ (· ∈ l) s → New τ l n →
    ∃ τ' m, (∀ y ∈ l, τ' y = τ y) ∧ New τ' (xs.foldl (fun z x => (D.kept o τ' x z).2) (s, l)).2 m := by
  induction xs with
  | nil => exact fun s l n τ _ _ h => ⟨τ, n, fun _ _ => rfl, h⟩
  | cons x xs ih =>
    intro s l n τ hn ok h
    have hx' := hx x List.mem_cons_self
    rw [List.length_cons, Nat.mul_succ] at hn
    obtain ⟨τ₁, e, k⟩ := one hD hx' (by omega) ok h w le_rfl
    have ok₁ := hD.stay _ _ _ _ ok e
    rw [List.take_of_length_le (hD.len _ _ x s hx' ok₁).1] at k
    obtain ⟨τ₂, m, e', k'⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (D.h τ₁ x s).2 _ _ τ₁ (by omega)
      (hD.keep _ _ x s hx' (hD.mono _ _ _ _ ok₁ fun _ => List.mem_append_right _) fun _ => List.mem_append_left _) k
    have a1 := fun y hy => e' y (List.mem_append_right _ hy)
    have a2 := fun y hy => e' y (List.mem_append_left _ hy)
    have r := hD.ord _ τ₁ τ₂ x s w hx' ok₁ a1 fun y hy => a2 y (List.mem_of_mem_take hy)
    rw [List.take_of_length_le ((hD.len _ _ x s hx' ok₁).1.trans w.le_succ),
      List.take_of_length_le ((hD.len _ _ x s hx' (hD.stay _ _ _ _ ok₁ a1)).1.trans w.le_succ)] at r
    refine ⟨τ₂, m, fun y hy => (a1 y hy).trans (e y hy), ?_⟩
    simpa only [List.foldl_cons, Link.Look.kept, hx', Bool.false_eq_true, if_false, r, hD.loc _ τ₁ τ₂ x s hx' ok₁ a1 a2] using k'
end Fresh
def Way.nil {A : Type} : Way A := ⟨fun _ _ => [], fun _ => [], fun _ => []⟩
def toDeal : List (Act ℕ W) := [.start 0 0, .approve 0 (.committee r4), .approve 0 job, .read 0 0 (.opn Digests.Wit.keygen),
  .loc 0 (.join Digests.Wit.keygen), .loc 0 (.deal (.deal Digests.Wit.keygen 1 [] [4]))]
theorem dealt_on {D : Digs ℕ W} {c : Ctx Fq W ℕ} {way} (h1 : c.cor = fun q => decide (q = 3)) (h2 : c.I.N = 256) :
    ∃ ks H, (toDeal.foldl (fun σ a => (move (encryptSetup fun _ => 0) 0 0 (step D c way) a σ).getD σ) .init).Had
      (.dealt Digests.Wit.keygen ks H) := by
  have e := engine48 h1 h2
  have of {a a' σ σ'} (h1 : named (encryptSetup fun _ => 0) 0 0 σ a = some a') (h2 : step D c way a' σ = some σ')
      (h3 : used σ' = []) : move (encryptSetup fun _ => 0) 0 0 (step D c way) a σ = some σ' := by
    simp [move, h1, h2, Setup.Capped, h3]
  have k1 := of (a := .start 0 0) (σ := .init) rfl (by have := on1 e; exact this) rfl
  have k2 := of (a := .approve 0 (.committee r4)) (a' := .approve 0 (.committee r4)) (σ := ⟨[new 0 []], [], []⟩)
    (by
      simp only [named]
      rw [Setup.resolve, if_pos]
      rw [degree_r4]; exact (congrArg (· * q ^ 4) eps_four).le) (by have := on2 e; exact this) rfl
  have k3 := of (a := .approve 0 job) (σ := ⟨[new 0 [.ok (.committee r4)]], [], []⟩) rfl (by have := on3 e; exact this) rfl
  have k4 := of (a := .read 0 0 (.opn Digests.Wit.keygen)) (σ := ⟨[new 0 m2], [], []⟩) rfl (by have := on4 e; exact this) rfl
  have k5 := of (a := .loc 0 (.join Digests.Wit.keygen)) (σ := ⟨[heard m2], [], []⟩) rfl (by have := on5 e; exact this) rfl
  obtain ⟨⟨hn, hf, hm⟩, -⟩ := keygen_four (A := W)
  have hl : c.live (heard (.joined Digests.Wit.keygen 1 [] :: m2)) Digests.Wit.keygen = some (1, []) := live_heard (by simp [Proc.joinedAt, heard])
  have hp : c.prevFor .none (heard (.joined Digests.Wit.keygen 1 [] :: m2)) Digests.Wit.keygen 1 = some [] := rfl
  have hk := keys48 (τ := 0)
  rw [show Digests.plain (0 : Place W → W) = 0 from funext fun x => by cases x <;> rfl] at hk
  obtain ⟨r, hr, H, h3, h4⟩ : ∃ r, dealing D c (c.auth ⟨[heard (.joined Digests.Wit.keygen 1 [] :: m2)], hails, []⟩)
      (heard (.joined Digests.Wit.keygen 1 [] :: m2)) way (.deal Digests.Wit.keygen 1 (keys 0 Digests.Wit.keygen 1 1) [4]) = some r ∧
      ∃ H, .dealt Digests.Wit.keygen (keys 0 Digests.Wit.keygen 1 1) H ∈ r.facts ∧ ∀ s st run pub, .used s st run pub ∉ r.facts := by
    simp only [dealing, hl, hp, Option.bind_some]
    rw [if_pos (by simp [Proc.dealtHd, Proc.dealtAt, heard, m2, hn, hf, hk.1, nOk, memberSet, hm]; exact hk.2)]
    exact ⟨_, rfl, _, List.mem_cons_self, by simp⟩
  have k6 := of (a := .loc 0 (.deal (.deal Digests.Wit.keygen 1 [] [4]))) (σ := ⟨[heard (.joined Digests.Wit.keygen 1 [] :: m2)], hails, []⟩)
    (a' := .loc 0 (.deal (.deal Digests.Wit.keygen 1 (keys 0 Digests.Wit.keygen 1 1) [4]))) (by
      simp [named, Setup.resolve, Setup.resolve₂, State.running, heard, positionOf, Proc.joinedAt, Option.filter])
    (show Option.map _ _ = _ from congrArg _ hr) (by
      simp only [used, State.add, List.set_cons_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filterMap_eq_nil_iff, List.mem_append]
      rintro y (hy | hy)
      · cases y <;> first | rfl | exact absurd hy (h4 _ _ _ _)
      · simp only [heard, m2, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> rfl)
  simp only [toDeal, List.foldl_cons, List.foldl_nil, k1, k2, k3, k4, k5, k6, Option.getD_some]
  exact ⟨_, H, _, List.mem_cons_self, List.mem_append_left _ h3⟩
theorem last_fold (S : Scene K48) (as : List (Act ℕ W)) (way) (e : S.l = as.map (·, way)) :
    S.last = as.foldl (fun σ a => (move S.p S.τ S.ς (step (digs S.p S.h S.h) S.c way) a σ).getD σ) .init := by
  rw [Scene.last, Scene.at', List.take_length, e, List.foldl_map]
  symm
  exact List.foldl_hom Prod.fst (init := (State.init, [])) fun _ _ => rfl
theorem deals (hL : Local K48) : Deals := by
  obtain ⟨M, hG, h0, -⟩ := hL (encryptSetup fun _ => 0) Wit.pub0 0 0 0 0 (encryptSetup_ok _)
  obtain ⟨h, m, -, k⟩ := Fresh.many hG (toDeal.map (.act · .nil)) (by simp [oracle]) .init [] 0 0
    (by decide +kernel)
    (hG.mono _ _ _ _ (h0 0) fun _ => False.elim) ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
  let S : Scene K48 := ⟨encryptSetup fun _ => 0, Wit.pub0, 0, h, 0, 0, 0, toDeal.map (·, .nil)⟩
  have e : S.at' S.l.length = (toDeal.map (Call.act · .nil)).foldl
      (fun z x => ((look S.p S.u S.H S.τ S.ς S.π M).kept oracle h x z).2) (.init, []) := by
    simp only [Scene.at', List.take_length, S, List.foldl_map]
    rfl
  refine ⟨S, ⟨encryptSetup_ok _, Wit48.binds, fun _ _ => zero_mem _, ?_⟩, Digests.Wit.keygen, ?_⟩
  · rintro ⟨a, ha, b, hb, ne, eq⟩
    simp only [Scene.D, Link.graph, List.mem_toFinset, List.mem_map, e] at ha hb
    obtain ⟨⟨y, hy, rfl⟩, y', hy', rfl⟩ := And.intro ha hb
    exact ne (k.2 y hy y' hy' (Fin.ext eq))
  · rw [last_fold S toDeal .nil rfl]
    exact dealt_on (D := digs S.p h h) (c := S.c) (way := .nil) rfl rfl
end Gyre.Async.Hashed
