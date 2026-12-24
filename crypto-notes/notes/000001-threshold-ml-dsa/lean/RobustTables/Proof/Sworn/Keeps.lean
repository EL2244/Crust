import RobustTables.Proof.Sworn.KeepsRear

/-! # Each move keeps the invariant, and named sources keep their wires -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open RobustTables.Pairs (Whole Before mem_pure mem_map mem_seq mem_rear move_stage)
namespace Keeping
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {ε : ℝ} {a : All X} {F F' : X.Front} {W W' : X.Held} {V V' : Vault p}

/-! ## Ahead of the message -/
/-- The key is named before each lock and each statement, and named residues are residues. -/
structure Firsts (F : X.Front) : Prop where
  first : ∀ j b, F.stage j b = .fresh ∨ F.stage j b = .gone ∨ F.names none ≠ none
  trim : ∀ y m, F.names y = some m → Residues m
  fore : ∀ j, ∀ c ∈ F.told j, F.names none ≠ none
/-- Names and points stay. -/
structure Grew (F F' : X.Front) : Prop where
  names : ∀ y, F.names y ≠ none → F'.names y = F.names y
  points : ∀ n, F.names (some (.attempt n)) ≠ none → F'.points n = F.points n
theorem Grew.same (b : F'.names = F.names) (c : F'.points = F.points) : Grew F F' := ⟨fun _ _ => by rw [b], fun _ _ => by rw [c]⟩
theorem Firsts.named (h : Firsts F) {j b} (u : F.stage j b ≠ .fresh) (w : F.stage j b ≠ .gone) : F.names none ≠ none :=
  ((h.first j b).resolve_left u).resolve_left w
theorem Firsts.stages (h : Firsts F) (b : F'.names = F.names) (c : F'.told = F.told)
    (d : ∀ j n, F'.stage j n = F.stage j n ∨ F'.stage j n = .gone ∨ F.names none ≠ none) : Firsts F' := by
  refine ⟨fun j n => ?_, b ▸ h.trim, by rw [b, c]; exact h.fore⟩
  rw [b]; rcases d j n with e | e
  exacts [e ▸ h.first j n, .inr e]
theorem Firsts.moves (h : Firsts F) {j b s} (u : F'.names = F.names) (c : F'.told = F.told) (d : F'.stage = (F.move j b s).stage)
    (e : s = .gone ∨ F.names none ≠ none) : Firsts F' :=
  h.stages u c fun l n => by
    rw [d, move_stage]; split_ifs
    exacts [.inr e, .inl rfl]
theorem Firsts.tell (h : Firsts F) {j} (c : X.Fore) (e : F.names none ≠ none) (s) : Firsts { F.tell j c with summed := s } :=
  ⟨h.first, h.trim, fun _ _ _ => e⟩
theorem Firsts.note (h : Firsts F) (made) (x : X.Move) (t : ∀ y m n, x = .name y m n → Residues m) : Firsts (F.note made x) ∧ Grew F (F.note made x) := by
  have same : Firsts F ∧ Grew F F := ⟨h, .same rfl rfl⟩
  cases x with
  | name y n k =>
    simp only [Front.note]; split_ifs with e
    swap
    · exact same
    have old {z} (u : F.names z ≠ none) : update F.names y (some n) z = F.names z := update_of_ne (by rintro rfl; exact u e.1) ..
    refine ⟨⟨fun j b => (h.first j b).imp_right (Or.imp_right fun u => (old u).trans_ne u), fun z m u => ?_, fun j c u => ?_⟩,
      fun _ => old, fun b u => if_neg (by rintro rfl; exact u e.1)⟩
    · by_cases w : z = y
      · subst w
        simp only [update_self, Option.some.injEq] at u
        subst u
        exact t _ _ _ rfl
      · exact h.trim z m ((update_of_ne w ..).symm.trans u)
    · exact (old (h.fore j c u)).trans_ne (h.fore j c u)
  | spoil b => simp only [Front.note]; split_ifs; exacts [same, ⟨h.stages rfl rfl fun _ _ => .inl rfl, .same rfl rfl⟩]
  | ready j b =>
    simp only [Front.note]; split_ifs with e
    exacts [⟨h.moves rfl rfl rfl (.inr (h.named (j := j) (b := b) (by simp [e.1]) (by simp [e.1]))), .same rfl rfl⟩, same]
  | pass j b K =>
    simp only [Front.note]; split_ifs with e
    exacts [⟨h.moves rfl rfl rfl (.inr (h.named (j := j) (b := b) (by simp [e.1]) (by simp [e.1]))), .same rfl rfl⟩, same]
  | dismiss j b => exact ⟨h.moves rfl rfl rfl (.inl rfl), .same rfl rfl⟩
  | late x =>
    cases x with
    | call x named =>
      cases x with
      | restart j =>
        refine ⟨h.stages rfl rfl fun l n => ?_, .same rfl rfl⟩
        by_cases e : l = j
        · subst e; simp only [Front.note, update_self]; split_ifs with u
          exacts [.inl u.symm, .inr (.inl rfl)]
        · exact .inl (congrFun (update_of_ne e ..) n)
      | _ => exact same
    | _ => exact same
  | _ => exact same

/-! ## Wires -/
theorem stays_of (b : ∀ y, F.names (some y) ≠ none → y ∈ W.desk.book.made) (g : Grew F F') (t : After.Grows W.desk V W'.desk V') :
    Stays key a (F, W, V) (F', W', V') := fun src h => by
  refine ⟨⟨(g.names _ h.1).trans_ne h.1, fun y e => (g.names _ (h.2 y e)).trans_ne (h.2 y e)⟩, fun k side => ?_⟩
  have n (y) (e : Item.attempt y ∈ src.items) := t.nonces y (b _ (h.2 _ e))
  have κ (y) (e : Item.kit y ∈ src.items) := t.kits y (b _ (h.2 _ e))
  have c (y) (e : Item.coin y ∈ src.items) := t.coins y (b _ (h.2 _ e))
  have e : Ledger.named F' src side = Ledger.named F src side := by
    simp only [Ledger.named]
    congr 1
    · funext y
      refine if_ctx_congr Iff.rfl (fun u => ?_) fun _ => rfl
      rw [Front.at', Front.at', g.names]
      cases y with
      | none => exact h.1
      | some y => exact h.2 y (u y rfl)
    · exact funext fun y => if_ctx_congr Iff.rfl (fun u => g.points y (h.2 _ u)) fun _ => rfl
  simp only [worldOf, e, values]
  congr 1
  · congr 1 <;> funext y <;> refine if_ctx_congr Iff.rfl (fun u => ?_) fun _ => rfl <;> first | rw [n y u] | rw [κ y u] | rw [c y u]
  · exact funext fun y => if_ctx_congr Iff.rfl (fun u => by rw [n y u]) fun _ => rfl
  · congr 1 <;> funext y <;> refine if_ctx_congr Iff.rfl (fun u => ?_) fun _ => rfl <;> first | rw [n y u] | rw [κ y u] | rw [c y u]

/-! ## All moves -/
theorem firsts (h : Kept C C' key a (F, W, V)) : Firsts F := ⟨h.first, h.trim, h.fore⟩
theorem lists (h : Kept C C' key a (F, W, V)) : Lists W := ⟨h.seen, h.rows⟩
theorem kept_of (h : Kept C C' key a (F, W, V)) (w : Whole C C' key a (F', W', V')) (f : Firsts F' ∧ Grew F F') (l : Lists W')
    (d : ∀ k m, W'.desk.named k = some m → F.names k = some m) (t : After.Grows W.desk V W'.desk V') :
    Kept C C' key a (F', W', V') ∧ Stays key a (F, W, V) (F', W', V') :=
  ⟨⟨w, f.1.first, fun k m e => (f.2.names k ((d k m e).trans_ne nofun)).trans (d k m e), f.1.trim, f.1.fore, l.seen, l.rows⟩,
    stays_of h.whole.2.names f.2 t⟩
/-- Only the record ahead of the message changes. -/
theorem kept_front (h : Kept C C' key a (F, W, V)) (w : Whole C C' key a (F', W, V)) (f : Firsts F' ∧ Grew F F') :
    Kept C C' key a (F', W, V) ∧ Stays key a (F, W, V) (F', W, V) := kept_of h w f (lists h) h.desk (Pairs.grows_refl ..)
theorem kept_step (h : Kept C C' key a (F, W, V)) (f : Firsts F' ∧ Grew F F') (x : X.Step)
    (hx : ∀ j y named, x = .call (.hold j y) named → ∀ k, k = none ∨ k = some y → F.names k = some (named k)) {r}
    (e : r ∈ (fixed a (lift (step C C' Q key x (W, V)))).support) (w : Whole C C' key a (F', r.2)) :
    Kept C C' key a (F', r.2) ∧ Stays key a (F, W, V) (F', r.2) := by
  obtain ⟨t, e⟩ := mem_rear a e
  obtain ⟨l, c⟩ := step_more h.whole.1 (lists h) x e
  refine kept_of h w f l (fun k m u => ?_) (Pairs.step_keeps h.whole.1 x e).2
  rcases c k m u with z | ⟨j, y, named, z, v, b⟩
  exacts [h.desk k m z, b ▸ hx j y named z k v]
theorem at_named {k} (e : F.names k ≠ none) : F.names k = some (F.at' k) := by
  obtain ⟨m, u⟩ := Option.ne_none_iff_exists'.1 e
  rw [Front.at', u]; rfl
theorem move_late (x : X.Step) (F W V) : (∃ y, move C C' Q key (.late x) (F, W, V) = pure (y, F, W, V)) ∨ (∀ j y named, x ≠ .call (.hold j y) named) ∧
    move C C' Q key (.late x) (F, W, V) = (fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (step C C' Q key x (W, V)) := by
  cases x with
  | call x named => cases x <;> first | exact .inr ⟨nofun, rfl⟩ | exact .inl ⟨_, rfl⟩
  | _ => exact .inr ⟨nofun, rfl⟩
theorem move_kept (ok : X.Ok ε) (x : X.Move) (s : X.State) (h : Kept C C' key a s) (hx : ∀ y m n, x = .name y m n → Residues m) {r}
    (e : r ∈ (fixed a (move C C' Q key x s)).support) : Kept C C' key a r.2 ∧ Stays key a s r.2 := by
  obtain ⟨F, W, V⟩ := s
  have w := Pairs.move_keeps ok x _ h.whole e
  have f := firsts h
  have same := kept_front h h.whole ⟨f, .same rfl rfl⟩
  cases x with
  | ask | keys | judge => obtain ⟨_, -, rfl⟩ := mem_map.1 e; exact same
  | shown => rw [mem_pure.1 e]; exact same
  | name y m n => obtain rfl := mem_pure.1 e; exact kept_front h w (f.note _ (.name y m n) hx)
  | spoil b => obtain rfl := mem_pure.1 e; exact kept_front h w (f.note _ (.spoil b) hx)
  | ready j b => obtain rfl := mem_pure.1 e; exact kept_front h w (f.note _ (.ready j b) hx)
  | pass j b K => obtain rfl := mem_pure.1 e; exact kept_front h w (f.note _ (.pass j b K) hx)
  | dismiss j b => obtain rfl := mem_pure.1 e; exact kept_front h w (f.note _ (.dismiss j b) hx)
  | lock j b =>
    simp only [Firm.move] at e
    split_ifs at e with c
    · obtain ⟨_, -, e⟩ := mem_seq.1 e
      obtain ⟨_, -, e⟩ := mem_seq.1 e
      obtain rfl := mem_pure.1 e
      exact kept_front h w ⟨f.moves rfl rfl rfl (.inr c.2.2.1), .same rfl rfl⟩
    · rw [mem_pure.1 e]; exact same
  | hold j y =>
    simp only [Firm.move] at e
    split_ifs at e with c
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 e
      have st : F.stage j (X.batch y) ≠ .fresh ∧ F.stage j (X.batch y) ≠ .gone := by
        cases y with
        | attempt n => have := c.1; simp [this]
        | kit n => rcases c with c | c <;> simp [c]
        | coin n => rcases c with c | c <;> simp [c]
      refine kept_step h ⟨f, .same rfl rfl⟩ _ ?_ hu w
      rintro _ _ _ ⟨⟩ k (rfl | rfl)
      exacts [at_named (f.named st.1 st.2), at_named (h.whole.2.named st.1 st.2 _ (((ok.items _).2 _).2 rfl))]
    · rw [mem_pure.1 e]; exact same
  | commit j n =>
    simp only [Firm.move] at e
    by_cases c : F.MayHold j (.attempt n) ∧ W.desk.Waits j n
    swap
    · rw [if_neg c] at e; rw [mem_pure.1 e]; exact same
    rw [if_pos c] at e
    obtain ⟨u, hu, e⟩ := mem_seq.1 e
    obtain ⟨t, hu⟩ := mem_rear a hu
    rw [After.law_lift] at hu
    obtain ⟨b, g⟩ := Pairs.commit_keeps h.whole.1 (insert (j, n) W.desk.committed) hu
    have := kept_of h ⟨b, h.whole.2.grow g.made g.nonces⟩ ⟨f, .same rfl rfl⟩ ⟨h.seen, h.rows⟩ h.desk g
    rw [mem_pure.1 e]
    split_ifs
    exacts [this, this, same]
  | audit j n =>
    simp only [Firm.move] at e
    split_ifs at e
    · obtain ⟨_, -, rfl⟩ := mem_map.1 e; exact same
    · rw [mem_pure.1 e]; exact same
  | sums j n s =>
    simp only [Firm.move] at e
    split_ifs at e with c
    · obtain ⟨y, -, rfl⟩ := mem_map.1 e
      exact kept_front h w ⟨f.tell _ (f.named (c.1.1.trans_ne nofun) (c.1.1.trans_ne nofun)) _, .same rfl rfl⟩
    · rw [mem_pure.1 e]; exact same
  | single j n =>
    simp only [Firm.move] at e
    split_ifs at e with c
    · obtain ⟨y, -, rfl⟩ := mem_map.1 e
      exact kept_front h w ⟨f.tell _ (f.named (c.1.trans_ne nofun) (c.1.trans_ne nofun)) F.summed, .same rfl rfl⟩
    · rw [mem_pure.1 e]; exact same
  | late x =>
    rcases move_late (C := C) (C' := C') (Q := Q) (key := key) x F W V with ⟨y, c⟩ | ⟨b, c⟩ <;> rw [c] at e
    · rw [mem_pure.1 e]; exact same
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 e
      exact kept_step h (f.note _ (.late x) hx) x (fun j y named z => (b j y named z).elim) hu w
end Keeping
open Keeping

theorem keeps : Keeps := fun _ _ _ _ _ _ _ _ fine =>
  ⟨⟨⟨Pairs.sound_first, Before.first⟩, fun _ _ => .inl rfl, nofun, nofun, nofun, nofun, nofun⟩, fun x s h hx _ e => move_kept fine.ok x s h hx e⟩

end RobustTables.Sworn
