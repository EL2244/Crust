import Graupel.Proof.Layer.All
import Graupel.Proof.SignCoreEnd
import Graupel.Proof.SignSetCount
import Graupel.Proof.TextLaw
import Graupel.Proof.Top.KeyWorld
open Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: an input of the hash whose answer begins as the input does

A signature that is valid under the written values of the hash is valid under the true hash, unless the μ of a signed
message equals tr. Then the answer of the hash at tr followed by that message begins with the same 64 bytes as the input.
This module bounds the chance of such an input among those that the simulator reads. -/
noncomputable section
namespace Graupel.Key
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Games
open Common (Game Gains onSide)
open Common.Hop (Seen reads logger lower raise)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine)

abbrev Mixed := Prog (Bytes ⊕ Sign.Inner) Both
def bothLaw : (z : Bytes ⊕ Sign.Inner) → PMF (Both z) | .inl _ => unif Out | .inr z => Inner.dist z
/-- A stock key, with the simulator's data. -/
def keys : PMF Sign.Plain := (unif Mat).bind fun A => (Stock.key.map (image A)).bind fun T => plains C (A, T)
def named : Call Sign.Inner (Fin 8) → List Bytes | .use (.moment y) => y.m.toList | _ => []
abbrev Noted := (Tries E.Block × Cover) × List Bytes
/-- The simulator, with a list of the messages of accepted moments. -/
def noting (k : Sign.Plain) (x : Call Sign.Inner (Fin 8)) (s : Noted E) : Mixed (InReply x × Noted E) :=
  (fun r => (r.1, r.2, if r.2.1.used.length = s.1.1.used.length + 1 then named x ++ s.2 else s.2)) <$>
    (simulated C E outer k).serve C k.pk x s.1
def rare : (z : Bytes ⊕ Sign.Inner) → Set (Both z) | .inl y => {o : Out | take 64 o = y.take 64} | .inr _ => ∅
def ask (y : Bytes) : Mixed Out := call (Sum.inl y)
def loops (pk : PK) (l : List Bytes) : Mixed Bool := ask pk.encode >>= fun o =>
  (fun L => decide (∃ a ∈ L, a.2 ∈ rare a.1)) <$> reads (l.map fun m => Sum.inl (take 64 o ++ m))
def looped : Game Given InReply Output :=
  .on bothLaw ((fun k => (k.given, k, (Tries.start, fun _ => none), [])) <$> sample (keys C))
    (fun x (s : Sign.Plain × Noted E) => (fun r => (r.1, s.1, r.2)) <$> noting C E s.1 x s.2) fun _ s => loops s.1.pk s.2.2

/-! ## The chance at one input -/
def head (o : Out) : Fin 64 → Fin 256 := fun i => o (i.castLE (by decide))
theorem take_head (o : Out) : take 64 o = List.ofFn (head o) := List.ext_getElem
  (by simp only [take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [take, head, List.getElem_take, List.getElem_ofFn]; rfl
theorem few (z : Bytes ⊕ Sign.Inner) (h : z.isLeft) : (bothLaw z).toOuterMeasure (rare z) ≤ .ofReal (1 / 2 ^ 512) := by
  rcases z with y | z
  swap; · cases h
  have law : (unif Out).map head = unif (Fin 64 → Fin 256) :=
    (Text.map_first' (n := 64) (by decide)).trans Text.unif_pi.symm
  by_cases e : ∃ o : Out, take 64 o = y.take 64
  swap; · exact le_of_eq_of_le ((congrArg _ (Set.eq_empty_of_forall_notMem (not_exists.1 e))).trans (MeasureTheory.measure_empty)) zero_le
  obtain ⟨o', e⟩ := e
  have s : rare (.inl y) = head ⁻¹' {head o'} := Set.ext fun o => by
    show take 64 o = y.take 64 ↔ head o = head o'
    rw [← e, take_head, take_head, List.ofFn_inj]
  show (unif Out).toOuterMeasure (rare (.inl y)) ≤ _
  rw [s, ← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-! ## The points read at the end stand in the log -/
theorem leaves_loops (pk l L) : Leaves (fun r : Bool × Seen Both => r.1 = true → ∃ a ∈ r.2, a.2 ∈ rare a.1)
    ((loops pk l).serve (logger Sum.isLeft) L) := by
  rw [loops, Keygen.serve_bind']
  refine leaves_bind (leaves_true _) fun o _ => ?_
  rw [show ∀ (f : Seen Both → Bool) (p : Mixed (Seen Both)), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl,
    Keygen.serve_bind']
  refine leaves_bind (Rule.leaves_reads Sum.isLeft _ (fun z hz => ?_) _) fun s hs h => ?_
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hz; rfl
  · obtain ⟨a, ha, r⟩ := of_decide_eq_true h; exact ⟨a, hs.1 a ha, r⟩
theorem le_logged (B) : (looped C E).chance B ≤
    ((looped C E).logged Call.isOra Sum.isLeft fun _ _ l => ∃ a ∈ l, a.2 ∈ rare a.1).chance B := by
  refine le_of_eq_of_le ((Rule.logged_same (looped C E) Call.isOra Sum.isLeft B tools.plays tools.fixes).symm.trans
    (Rule.chance_logged (looped C E) Call.isOra Sum.isLeft B tools.fixes fun b _ => b)) (le_of_le_of_eq ?_
    (Rule.chance_logged (looped C E) Call.isOra Sum.isLeft B tools.fixes fun _ l => ∃ a ∈ l, a.2 ∈ rare a.1).symm)
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Rule.lazy_le _ ?_ _)
  refine leaves_bind (leaves_true _) fun y _ => leaves_bind (leaves_true _) fun r _ => ?_
  have e : raise ((looped C E).last r.1 r.2.1) = loops r.2.1.1.pk r.2.1.2.2 := raise_lower _
  refine (congrArg (fun t => Leaves _ (Prog.serve (logger Sum.isLeft) t r.2.2)) e).mpr ?_
  refine Keygen.leaves_mono (leaves_loops _ _ _) fun a h u => ?_
  simp only [decide_eq_true_eq] at u ⊢; exact h u

/-! ## Counts -/
theorem spends_lower {Z α : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n P} (h : Law.Spends c p n P) :
    Law.Spends (onSide c) (lower p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_lower {Z α : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n} (h : Law.Calls c p n) :
    Law.Calls (onSide c) (lower p) n := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_read (set y) : Law.Calls Sum.isLeft (Sign.read outer set y) 1 := by
  unfold Sign.read; cases set y; exacts [calls_one _, trivial]
theorem calls_reads (l : List (Bytes ⊕ Sign.Inner)) : Law.Calls Sum.isLeft (reads (V := Both) l) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨(Bool.toNat_le _).trans (Nat.le_add_left ..), fun _ => Law.calls_map.2 (Law.calls_mono ih (by
      have := Bool.toNat_le z.isLeft; simp only [List.length_cons]; omega))⟩
theorem calls_opens (k x mu b s) : Law.Calls Sum.isLeft ((simulated C E outer k).opens x mu b s) 16 := by
  refine calls_le (n := 0) (m := 16) (calls_sample _) (fun o => calls_add (n := 16 * 1) (m := 0)
    (calls_each fun _ => Law.calls_map.2 (calls_read ..)) fun c => calls_add (n := 0) (m := 0) ?_ fun _ => trivial) le_rfl
  cases firstGood c
  · exact fun _ _ => trivial
  · exact fun _ _ _ _ => trivial
theorem calls_closes (k x h) : Law.Calls Sum.isLeft ((simulated C E outer k).closes x h) 0 := by
  refine fun _ _ _ _ => Law.calls_map.2 (calls_ite (calls_sample _) (Law.calls_map.2 (calls_call _ le_rfl)))
/-- The calls of the hash that the game's own steps may still make. -/
def left (s : Noted E) : ℕ := (C.tries - s.1.1.used.length) * 19 + s.2.length + 1
theorem noting_spends (k : Sign.Plain) (x) (s : Noted E) (n : ℕ) (hx : ¬ x.isOra) (h : left C E s ≤ n) :
    Law.Spends Sum.isLeft (noting C E k x s) n fun r m => left C E r.2 ≤ m := by
  obtain ⟨⟨t, s⟩, l⟩ := s
  refine Law.spends_map.2 ?_
  have calm {β ρ : Type} {p : Mixed β} (c : Law.Calls Sum.isLeft p 0) {f : β → ρ × Tries E.Block × Cover} {l' : List Bytes}
      (e : ∀ b, (f b).2.1.used.length = t.used.length) : Law.Spends Sum.isLeft (f <$> p) n fun r m =>
        left C E (r.2, if r.2.1.used.length = t.used.length + 1 then l' else l) ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls c (Nat.zero_le _) fun b _ u => by
      simp only [left, e b, Nat.left_eq_add, one_ne_zero, if_false] at h ⊢; omega)
  have same {ρ : Type} {y : ρ} {l' : List Bytes} : Law.Spends Sum.isLeft (pure (y, t, s) : Mixed _) n fun r m =>
      left C E (r.2, if r.2.1.used.length = t.used.length + 1 then l' else l) ≤ m :=
    calm (p := pure ()) (f := fun _ => (y, t, s)) trivial fun _ => rfl
  rcases x with z | nb | x | x
  · exact (hx rfl).elim
  · rw [serve_more]
    refine calm ?_ fun b => by cases b <;> rfl
    show Law.Calls Sum.isLeft (fresh C E nb _ s) 0
    unfold fresh; split_ifs; exacts [fun _ _ => trivial, trivial]
  · by_cases r : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 r)]; exact same
    obtain ⟨b, r⟩ := r
    have room := r.2.2.2
    cases e : x.m with
    | none =>
      rw [serve_split _ C _ _ r e]
      refine Law.spends_map.2 (Law.spends_of_calls (k := 0) (calls_sample _) (Nat.zero_le _) fun _ _ u => ?_)
      simp only [left, Tries.shut, List.length_cons, if_true, named, e, Option.toList, List.nil_append] at h ⊢; omega
    | some m =>
      rw [serve_opens _ C _ _ r e]
      refine Law.spends_bind.2 (Law.spends_of_calls (SetAt.calls_digest (calls_read s) k.pk m) (by unfold left at h; dsimp only at h; omega)
        fun mu j u => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_opens C E k x mu b s) (by unfold left at h; dsimp only at h; omega) fun y i u' => ?_)
      show left C E ((t.opened x mu y.2.1, y.2.2), _) ≤ i
      simp only [left, Tries.opened, List.length_cons, if_true, named, e, Option.toList, List.cons_append, List.nil_append] at h ⊢
      omega
  · by_cases r : ∃ n a z, t.stage x.τ = .ready n a z
    swap; · rw [serve_locked _ C _ _ fun n a z e => r ⟨n, a, z, e⟩]; exact same
    obtain ⟨_, _, _, r⟩ := r
    rw [serve_lock _ C _ _ r]
    exact calm (calls_closes C E k x _) fun _ => rfl
theorem owned (B) : (looped C E).Own Call.isOra (onSide Sum.isLeft) B (own C) := by
  refine SetAt.own_of (looped C E) _ _ (fun s => left C E s.2) _ (fun _ k _ => ?_)
    (fun x s n hx h => spends_lower (Law.spends_map.2 (noting_spends C E s.1 x s.2 n hx h)))
    (fun o s => calls_lower (calls_le (n := 1) (m := s.2.2.length) (calls_one _)
      (fun _ => Law.calls_map.2 (Law.calls_mono (calls_reads _) (List.length_map ..).le)) ?_)) B
  · show (C.tries - 0) * 19 + 0 + 1 ≤ own C
    unfold Sign.own; omega
  · simp only [left]; omega
theorem profile : (looped C E).Profile Call.isOra (fun _ => false) fun _ => 1 := fun x s hx => by
  rcases x with z | _ | _ <;> try cases hx
  have e : (looped C E).host (.ora z) s = lower ((·, s) <$> reading outer s.2.1.2 z) := by
    refine congrArg lower ?_
    simp only [noting, serve_ora, Functor.map_map, named, List.nil_append, ite_self]; rfl
  refine ⟨lower (reading outer s.2.1.2 z), e.trans (Hop.via_map ..), fun _ => ?_⟩
  rcases z with (y | _) | z
  · show Weigh _ _ (lower (Sign.read outer s.2.1.2 y)) _
    unfold Sign.read; cases s.2.1.2 y; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem looped_le (B) (v : Gains) (b : v.Bounds Call.isOra B) :
    (looped C E).chance B ≤ max 0 (v.search 1 (own C) (1 / 2 ^ 512)) :=
  (le_logged C E B).trans (((tools.collides _ _ _ _ (looped C E) Call.isOra Sum.isLeft B).2 v 1 (own C) (profile C E) b).2
    rare _ (by positivity) few (owned C E B))
end Graupel.Key
