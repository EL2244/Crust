import Rime.Turns.Proof.Boxed
/-! # Rime in turns: counts of the layer into the box, and the step that asks for distinct digests -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open Rime.Masked (setting Wraps Session)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {α : Type} {form : Form}

section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {n a : ℕ}
theorem calls_route {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (hp : Law.Calls (fun _ => true) p n)
    (hr : ∀ x, Law.Calls c' (r x) a) : Law.Calls c' (p.via r) (a * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hp.1)
    exact calls_le (p := r x) (hr x) (fun y => ih y (hp.2 y)) (by simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.mul_succ]; omega)
theorem calls_served {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Law.Calls c p n)
    (hh : ∀ x s, Law.Calls c' (h x s) (c x).toNat) (s : σ) : Law.Calls c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact calls_le (p := h x s) (hh x s) (fun y => ih y.1 (hp.2 y.1) y.2) (by have := hp.1; omega)
theorem spends_left {p : Prog Q R α} {P : α → Prop} (h : Law.Calls c p n) (l : Leaves P p) (m : ℕ) :
    Law.Spends c p (n + m) fun b r => P b ∧ m ≤ r :=
  Pass.spends_up (spends_of h l) (Nat.le_add_right ..) fun _ _ _ e e' => ⟨e, by omega⟩
end

section
variable {c : Gates.Call ρ W T ⊕ Low ρ W → Bool} {a b d : ℕ} (hl : ∀ z, Law.Calls c (low z) a)
  (ha : ∀ gid mu, Law.Calls c (toGates (.send (.ap gid mu))) b) (hg : ∀ p i ap, c (.inl (.send (.give p i ap))) = false)
  (hs : ∀ x, c (.inl (.send (.shut x))) = false) (hk : ∀ y, Law.Calls c (toGates (.look y)) d)
include hl
theorem calls_midRime (g a' k room x s) : Law.Calls c (midRime (T := T) g a' k room x s) (a * Share.work ρ) := by
  refine Law.calls_map.2 ?_
  rw [via_via]
  refine calls_route (Share.works ρ W g a' room x s.base) fun y => ?_
  cases y with
  | pair j u => show Law.Calls c ((ite _ _ _ : Prog _ _ _).via low) a; split_ifs; exacts [(via_call ..).symm ▸ hl _, trivial]
  | _ => exact (via_call ..).symm ▸ hl _
include ha hg hs hk
theorem calls_midStep (g a' k room x s) : Law.Calls c (midStep (T := T) form g a' k room x s) (a * Share.work ρ + (3 * a + b + d)) := by
  have r (x s) := calls_midRime hl g a' k room x s
  cases x with
  | offer => exact Law.calls_map.2 (Law.calls_mono (r _ _) (by omega))
  | commit u salt => exact calls_ite trivial (Law.calls_map.2 (Law.calls_mono (r _ _) (by omega)))
  | approve Wk ctx M =>
    refine calls_ite (Law.calls_mono (n := a + (a + (a + 0) + (b + (ρ.n * 0 + 0)))) ?_ (by omega)) trivial
    exact calls_add (Law.calls_map.2 (hl _)) fun _ => calls_add (Share.calls_digest' (fun y => hl (.f y)) _ _) fun _ => calls_add (ha _ _) fun _ =>
      calls_add (calls_each fun _ => calls_ite (calls_ite trivial (Bound.none_call (hg ..))) trivial) fun _ => trivial
  | reveal u S Wk cms sum ctx M =>
    refine calls_ite (calls_add (r _ _) fun y => ?_) trivial
    split
    · exact Law.calls_mono (n := a + (b + (0 + 0))) (calls_add (Law.calls_map.2 (hl _)) fun _ => calls_add (ha _ _) fun _ =>
        calls_ite (calls_add (Bound.none_call (hs _)) fun _ => trivial) trivial) (by omega)
    · trivial
  | sign u sd ak =>
    refine Law.calls_map.2 ?_
    split
    · exact calls_ite (Law.calls_mono (n := b + (d + a * Share.work ρ)) (calls_add (ha _ _) fun _ => calls_add (hk _) fun _ =>
        calls_ite (r _ _) trivial) (by omega)) trivial
    · exact Law.calls_mono (r _ _) (by omega)
theorem calls_midHost (C' x s) (o : ¬ isOra form x) : Law.Calls c (midHost (T := T) form C' x s) (a * Share.work ρ + (3 * a + b + d)) := by
  obtain ⟨s, pts⟩ := s
  cases x with
  | s x => exact (o rfl).elim
  | f y => exact (o rfl).elim
  | request i l free x =>
    rw [midHost]; split
    · exact Law.calls_map.2 (calls_midStep hl ha hg hs hk ..)
    · trivial
  | _ => exact Law.calls_map.2 (Share.calls_drawn _ _)
end
theorem calls_midLast {Q : Type} {R : Q → Type} {c : Q → Bool} {f : Bytes → Prog Q R Out} {a : ℕ} (h : ∀ y, Law.Calls c (f y) a) (o)
    (s : Mid ρ W T form) : Law.Calls c (midLast form f o s) (a * 14) := by
  rw [midLast_via]
  exact calls_route (calls_ite trivial (Share.calls_elim trivial fun _ => Share.calls_verdict (fun y => calls_one y) ..)) h
theorem calls_midFirst {Q : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} :
    Law.Calls c (midFirst (ρ := ρ) (W := W) (T := T) form : Prog Q R _) n := fun _ _ _ _ _ _ => trivial
theorem toBox_profile (C' : PieceSet (setting ρ W)) {o' : Gates.Call ρ W T → Bool} (h : ∀ y, o' (.ask y)) :
    (toBox form C').Profile (isOra form) o' (max · 1) := by
  rintro ((x | _ | x) | y | _ | _ | _ | _ | _) s o <;> try cases o
  · exact ⟨low (.s x), rfl, fun k => weigh_side _ (le_max_right ..)⟩
  · exact ⟨toGates (.ask (.ap ..)), rfl, fun k => weigh_below (h _) (le_max_left ..)⟩
  · exact ⟨toGates (.ask (.gate x)), rfl, fun k => weigh_below (h _) (le_max_left ..)⟩
  · exact ⟨lowF y, rfl, fun k => weigh_side _ (le_max_right ..)⟩
theorem toBox_own (C' : PieceSet (setting ρ W)) {c : Gates.Call ρ W T → Bool} {d : ℕ} (hs : ∀ m, c (.send m) = false)
    (hk : ∀ y, (c (.look y)).toNat ≤ d) (B : Player ρ W T form true) {N} (hN : Sends (isOra form) B N) :
    (toBox form C').Own (isOra form) (onBelow c) B (d * (N + 2)) := by
  have l (z : Low ρ W) : Law.Calls (onBelow c) (low (T := T) z) 0 := Bound.none_call rfl
  refine (Hop.owns _ _ _ _ _ _ _ _ (toBox form C') _ _ B N hN).1 (fun _ => True) d ⟨fun _ => Law.calls_iff.1 calls_midFirst,
    fun x s o _ => Law.calls_iff.1 (Law.calls_mono (calls_midHost (b := 0) l (fun _ _ => Bound.none_call (hs _)) (fun _ _ _ => hs _)
      (fun _ => hs _) (fun y => calls_call _ (hk y)) C' x s o) (by omega)), fun o s _ => Law.calls_mono (calls_midLast (fun y => l _) o s) (by omega)⟩
theorem mid_ne : Nonempty (Mid ρ W T form) :=
  ⟨⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => ⟨⟨none, none⟩, false, none⟩, []⟩, []⟩
theorem passed : Passed := fun ρ W T form C' _ _ B v N hv hN => by
  refine ⟨(Hop.passes _ _ _ _ _ _ _ _ (toBox form C') _ _ _ (toBox_profile C' fun _ => rfl)).1 mid_ne B v 0
    (by simpa using toBox_own (d := 0) C' (fun _ => rfl) (fun _ => le_rfl) B hN) hv, ?_⟩
  have := (Hop.passes _ _ _ _ _ _ _ _ (toBox form C') _ (fun c => !(c matches .look _)) _ (toBox_profile C' fun _ => rfl)).2.1 B (1 * (N + 2))
    (toBox_own C' (fun _ => rfl) (fun _ => le_rfl) B hN) ()
  rw [one_mul] at this
  exact Share.calls_sub (fun x h => by cases x <;> first | rfl | cases h) this

/-! ## Distinct digests -/
theorem short_midStep (g a k room x s) : Leaves (fun r => r.2.length ≤ 4) (midStep (ρ := ρ) (W := W) (T := T) form g a k room x s) := by
  cases x with
  | offer => exact leaves_map _ fun _ => Nat.zero_le _
  | commit u salt => exact Share.leaves_ite (fun _ => Nat.zero_le _) fun _ => leaves_map _ fun _ => Nat.zero_le _
  | approve Wk ctx M =>
    exact Share.leaves_ite (fun _ => Share.leaves_any _ fun _ => Share.leaves_any _ fun _ => Share.leaves_any _ fun _ =>
      Share.leaves_any _ fun _ => (by decide : 2 ≤ 4)) fun _ => Nat.zero_le _
  | reveal u S Wk cms sum ctx M =>
    refine Share.leaves_ite (fun _ => Share.leaves_any _ fun r => ?_) fun _ => Nat.zero_le _
    split
    · exact Share.leaves_any _ fun _ => Share.leaves_any _ fun _ => Share.leaves_ite (fun _ _ => le_refl 4) fun _ => le_refl 4
    · exact Nat.zero_le _
  | sign u sd ak => exact leaves_map _ fun _ => Nat.zero_le _
theorem short_midHost (C' x) (s : Mid ρ W T form) : Leaves (fun r => r.2.2.length ≤ s.2.length + 4) (midHost form C' x s) := by
  obtain ⟨s, pts⟩ := s
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> try exact leaves_map _ fun _ => Nat.le_add_right ..
  rw [midHost]; split
  · exact leaves_bind (short_midStep ..) fun r h => by show (r.2 ++ pts).length ≤ _; rw [List.length_append]; dsimp only; omega
  · exact Nat.le_add_right ..
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (l : Leaves P p)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact Share.leaves_any (h x s) fun r => ih r.1 (l r.1) r.2
theorem leaves_routed {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (l : Leaves P p)
    (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact Share.leaves_any (h x) fun r => ih r (l r)
theorem calls_lower {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (onSide c) (lower p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_reads {Z : Type} {V : Z → Type} {c : Z → Bool} (l : List Z) : Law.Calls c (reads l : Prog Z V _) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact ⟨(Bool.toNat_le _).trans (by simp), fun _ => Law.calls_map.2 (Law.calls_mono ih (by have := (c z).toNat_le; simp; omega))⟩
/-- The calls that may reach a watched point. -/
def costs : Gates.Call ρ W T ⊕ Low ρ W → Bool | .inl (.send (.give ..)) | .inl (.send (.shut _)) => false | _ => true
theorem served_host (C' x) (s : Mid ρ W T form × Gates.Sent ρ) (o : ¬ isOra form x) : Law.Calls watch
    (Law.nest (midHost form C') (Hop.under Dealt.Ora.Ans Gates.idealHost) x s : Prog _ Both.Ans _) (Share.work ρ + 5) := by
  refine Law.calls_map.2 (calls_served (c := costs) (Law.calls_mono (calls_midHost (a := 1) (b := 1) (d := 1) (fun _ => calls_one _)
    (fun _ _ => calls_one _) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => calls_one _) C' x s.1 o) (by omega)) (fun y t => ?_) _)
  rcases y with (((_ | _ | x) | (_ | x | _) | (_ | x | _))) | z <;> try exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · show Law.Calls _ (second (_ <$> ite _ _ _)) _
    split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => by
    show Law.Calls _ (second (_ <$> ite _ _ _)) _
    split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩⟩
theorem head_law : (unif Out).map Share.head = unif Dig := Share.Draw.unif_restrict (Fin.castLE_injective (by decide : 64 ≤ 256))
theorem mark_law (z : Both ρ W T) (h : watch z) : (laws (Dealt.Ora.law (T := Masked.signer ρ W)) Side.law z).map (mark z) = unif Dig := by
  rcases z with (x | _ | _ | _) | (_ | _ | _ | _) <;> try cases h
  exacts [Share.law_mark x, head_law, PMF.map_id _]
theorem parted : Parted := fun ρ W T form C' _ _ B v N hv hN => by
  have e : Gates.ideal.chance ((toBox form C').run B) = (joined form C' false).chance B := by
    rw [Gates.ideal, Hop.box, comp_on, joined]
    congr 2
    funext o s
    simp only [toBox, decide_true, Bool.and_true, Bool.false_eq_true, if_false]
    change Mid ρ W T form × Gates.Sent ρ at s
    have z := serve_still (fun y => call (Sum.inl (Dealt.Ora.f y)) : (y : Bytes) → Prog (Both ρ W T) Both.Ans Out) (midLast form call o s.1) s.2
    rw [midLast_via lowF, serve_via]
    refine (congrArg (· >>= _) z).trans ?_
    rw [_root_.bind_map_left, ← midLast_via]
    rfl
  let pts (_ : Dealt.Output) (s : Mid ρ W T form × Gates.Sent ρ) := s.1.2
  have e' : (joined form C' false).ending watch pts (fun b l => b ∧ Apart mark l) = joined form C' true := by
    unfold Game.ending joined Game.on
    congr 1; funext o s
    simp only [lower, Common.via_bind, Common.via_map, Bool.false_eq_true, if_false, if_true, bind_pure, Bool.decide_and, Bool.decide_coe]
    rfl
  have pr : (joined (T := T) form C' false).Profile (isOra form) (fun _ => false) fun _ => 2 := by
    rintro ((x | _ | x) | y | _ | _ | _ | _ | _) s o <;> try cases o
    · exact ⟨lower (call (R := Both.Ans) (Sum.inl (Dealt.Ora.s x))), rfl, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
    · exact ⟨lower (call (R := Both.Ans) (Sum.inr (Side.ap ..))), rfl, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
    · refine ⟨lower (second (Gates.idealAt s.2 (.gate x))), ?_, fun _ => ⟨one_le_two, fun ap => ?_⟩⟩
      · show lower (_ <$> (_ <$> toGates (.ask (.gate x))).serve _ _) = _
        simp only [serve_map, toGates, serve_call, Hop.under, Gates.idealHost, second, lower, Common.via_map, Functor.map_map]; rfl
      · show Weigh _ _ (lower (second (ite _ _ _))) _
        split_ifs <;> exact weigh_side _ le_rfl
    · exact ⟨lower (call (R := Both.Ans) (Sum.inl (Dealt.Ora.f y))), rfl, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
  rw [e, ← e']
  refine ((((Hop.collides _ _ _ _ (joined form C' false) _ watch B).2 v 2 (watched ρ N) pr hv).1 Dig mark _ (by positivity)
    fun z z' y' w _ _ => Share.mass_dig _ (mark z) (mark_law z w) _).2 pts ?_).2
  have w := Share.work_ge ρ
  refine (Hop.owns _ _ _ _ _ _ _ _ _ _ _ B N hN).2.1 (fun (s : Mid ρ W T form × Gates.Sent ρ) m => (Share.work ρ + 9) * m + s.1.2.length + 14) _ ⟨fun _ => ?_, fun x s m o => ?_, fun o s m => ?_⟩
  · refine Pass.spends_up (spends_left (P := fun y : _ × Mid ρ W T form × Gates.Sent ρ => y.2.1.2 = []) (n := 0) (calls_lower (Law.calls_map.2 calls_midFirst))
      (by intro _ _ _; rfl) _) (Nat.zero_add _).le fun y r r' h e => ?_
    have := h.2; rw [h.1]; unfold watched at *; simp only [List.length_nil]; nlinarith
  · refine Pass.spends_up (spends_left (P := fun y : _ × Mid ρ W T form × Gates.Sent ρ => y.2.1.2.length ≤ s.1.2.length + 4) (calls_lower (served_host C' x s o))
      (leaves_routed (leaves_bind (P' := fun y : _ × Mid ρ W T form × Gates.Sent ρ => y.2.1.2.length ≤ s.1.2.length + 4)
        (leaves_serve (short_midHost C' x s.1) _ _) (by intro _ h; exact h)) _) ((Share.work ρ + 9) * m + s.1.2.length + 18))
      (by rw [Nat.mul_succ]; omega) fun y r r' h e => by have := h.1; have := h.2; omega
  · refine calls_le (n := 1 * 14) (m := s.1.2.length) (calls_lower (calls_le (m := 0) (calls_midLast (a := 1) (fun _ => calls_one _) o s.1) (fun _ => trivial) le_rfl))
      (fun _ => Law.calls_map.2 (calls_lower (Law.calls_mono (calls_reads _) (List.length_filter_le ..)))) (by omega)
end Rime.Turns
