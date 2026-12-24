import MoulinCores.Proof.Engine.LateLeftPriv

/-! # A start and an entry on patched records -/
noncomputable section
namespace MoulinCores.Run.LateLeft
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Unread
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C')
  (f : (F.setting C C').Func) (i : p.Party) (o : F.Order)

/-- The record of a new name. -/
def newRecord : (F.setting C C').Record :=
  let y := o.request (X.layout o)
  ⟨.inl o, y, fun k c => ((y.prog.reads k c).bind fun _ => ((f.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0,
    f.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
def CanStart : Prop := o.size ≤ F.most ∧ (o.request (X.layout o)).Fits i (f.salt i) 0
  (fun g k o => if f.holds i g then ((f.made g).bind (· k o)).bind (·.1) else none) (f.stood i)
/-- A start, once the name is known. -/
def startAt (w : F.Index → Vec 6 Fq) (rid : F.Dg) : Option (F.Dg × ℕ) × (F.setting C C').Func :=
  let B := (f.records rid).getD (newRecord X f o)
  if B.x = .inl o ∧ B.priv i = none then
    (some (rid, f.count i), { f.note rid (withPriv (update B.priv i (some w)) B) with
      salt := update f.salt i none, stand := put f.stand i (f.count i) (.joined rid) })
  else (none, { f with salt := update f.salt i none })
theorem user_start (w) : user X.profile (.start i (.inl o) w) f =
    if CanStart X f i o then startAt X f i o w <$> call (R := Hash.Ans _) (Setting.Hash.name (G := F.setting C C') (.inl o)) else pure (none, f) := by
  simp only [user, Rules.profile, CanStart]
  by_cases a : o.size ≤ F.most
  · simp only [a, if_true, true_and]
    exact if_congr .rfl (bind_pure_comp ..) rfl
  · simp only [a, if_false, false_and]

variable {X f i o} {key : Key} {m : F.Order × p.Party → F.Index → Pair}
theorem patch_getD (rid) : ((patchF key m f).records rid).getD (newRecord X (patchF key m f) o) =
    patchB key m ((f.records rid).getD (newRecord X f o)) := by
  show ((f.records rid).map (patchB key m)).getD _ = _
  cases f.records rid with
  | some B => rfl
  | none =>
    have : privs key m (newRecord X f o) = fun _ => none := funext fun j => (privs_none _ j).2 rfl
    simp only [Option.map_none, Option.getD_none, patchB, this]; rfl
theorem startAt_patch (w w' rid) (hw : ∀ B : (F.setting C C').Record, B = (f.records rid).getD (newRecord X f o) → B.x = .inl o → B.priv i = none →
      privs key m (withPriv (update B.priv i (some w)) B) i = some w') :
    startAt X (patchF key m f) i o w' rid = ((startAt X f i o w rid).1, patchF key m (startAt X f i o w rid).2) := by
  simp only [startAt, patch_getD]
  generalize hB : (f.records rid).getD (newRecord X f o) = B at hw
  by_cases c : B.x = .inl o ∧ B.priv i = none
  · rw [if_pos c, if_pos ⟨c.1, (privs_none B i).2 c.2⟩]
    have e : update (privs key m B) i (some w') = privs key m (withPriv (update B.priv i (some w)) B) := funext fun j => by
      by_cases a : j = i
      · subst a; rw [update_self, hw B rfl c.1 c.2]
      · rw [update_of_ne a]; unfold privs; dsimp only
        split
        · exact if_congr (by simp only [Waits, update_of_ne a]) rfl (update_of_ne a ..).symm
        · exact (update_of_ne a ..).symm
    have := patch_note (key := key) (m := m) f rid (withPriv (update B.priv i (some w)) B)
    rw [patchB, ← e] at this
    exact Prod.ext rfl (congrArg (fun s : (F.setting C C').Func => ({ s with
      salt := update f.salt i none, stand := put f.stand i (f.count i) (.joined rid) } : (F.setting C C').Func)) this)
  · rw [if_neg c, if_neg fun d => c ⟨d.1, (privs_none B i).1 d.2⟩]; rfl
theorem start_idle (h : ¬ (o.program = .attempts ∧ i ∈ p.signers o.crew)) (w) : user X.profile (.start i (.inl o) w) (patchF key m f) =
    (fun r => (r.1, patchF key m r.2)) <$> user X.profile (.start i (.inl o) w) f := by
  rw [user_start, user_start]
  show (if CanStart X f i o then _ else _) = _
  split_ifs
  · rw [Functor.map_map]
    refine congrArg (· <$> _) (funext fun rid => startAt_patch w w rid fun B _ hx _ => ?_)
    simp only [privs, hx]
    rw [if_neg fun d => h ⟨d.1, d.2.1⟩]; exact update_self ..
  · rfl
theorem given_new (h : Runs X f) (rid) {B} (e : B = (f.records rid).getD (newRecord X f o)) (hp : B.priv i = none) : B.given i o.sends = none := by
  cases hB : f.records rid with
  | none => rw [hB] at e; subst e; rfl
  | some B' => rw [hB] at e; subst e; exact h.fresh rid _ i hB hp _
theorem start_cell (h : Runs X f) (ha : o.program = .attempts) (hi : i ∈ p.signers o.crew) :
    user X.profile (.start i (.inl o) fun a => image key.1.2 (m (o, i) a)) (patchF key m f) =
    (fun r => (r.1, patchF key m r.2)) <$> user X.profile (.start i (.inl o) 0) f := by
  rw [user_start, user_start]
  show (if CanStart X f i o then _ else _) = _
  split_ifs
  · rw [Functor.map_map]
    refine congrArg (· <$> _) (funext fun rid => startAt_patch 0 _ rid fun B e hx hp => ?_)
    simp only [privs, hx]
    exact if_pos ⟨ha, hi, by simp, given_new (B := B) h rid e hp⟩
  · rfl
/-- Who waits after a start. -/
theorem pending_start (h : Runs X f) (w) : Leaves (fun r => ∀ o' j, Pending r.2 o' j ↔
    Pending f o' j ∨ (r.1 ≠ none ∧ o' = o ∧ j = i ∧ o.program = .attempts ∧ i ∈ p.signers o.crew)) (user X.profile (.start i (.inl o) w) f) := by
  rw [user_start]
  split_ifs
  · refine leaves_map (leaves_all _ fun rid o' j => ?_)
    simp only [startAt]
    generalize hB : (f.records rid).getD (newRecord X f o) = B
    split_ifs with c
    · have now (rid' B') : (f.note rid (withPriv (update B.priv i (some w)) B)).records rid' = some B' ↔
          if rid' = rid then withPriv (update B.priv i (some w)) B = B' else f.records rid' = some B' := by
        unfold Func.note; split_ifs with a
        · subst a; simp
        · simp [update_of_ne a]
      constructor
      · rintro ⟨rid', B', e, x, W⟩
        have := (now rid' B').1 e
        split_ifs at this with a
        · subst this a
          obtain rfl := Sum.inl.inj (x.symm.trans c.1)
          by_cases b : j = i
          · exact .inr ⟨nofun, rfl, b, W.1, b ▸ W.2.1⟩
          · have w : B.priv j ≠ none := by simpa [update_of_ne b] using W.2.2.1
            cases e' : f.records rid' with
            | none => rw [e'] at hB; subst hB; exact absurd rfl w
            | some B₀ => rw [e'] at hB; subst hB; exact .inl ⟨rid', _, e', x, W.1, W.2.1, w, W.2.2.2⟩
        · exact .inl ⟨rid', B', this, x, W⟩
      · rintro (⟨rid', B', e, x, W⟩ | ⟨-, rfl, rfl, a, b⟩)
        · by_cases a : rid' = rid
          · subst a
            obtain rfl : B' = B := by rw [e] at hB; exact hB
            have b : j ≠ i := fun b => W.2.2.1 (b ▸ c.2)
            exact ⟨rid', withPriv (update B'.priv i (some w)) B', (now _ _).2 (by rw [if_pos rfl]), x, W.1, W.2.1, by simpa [update_of_ne b] using W.2.2.1, W.2.2.2⟩
          · exact ⟨rid', B', (now _ _).2 (by rw [if_neg a]; exact e), x, W⟩
        · exact ⟨rid, withPriv (update B.priv j (some w)) B, (now _ _).2 (by rw [if_pos rfl]), c.1, a, b, by simp,
            given_new (B := B) h rid hB.symm c.2⟩
    · exact ⟨.inl, fun d => d.elim id fun d => absurd rfl d.1⟩
  · exact fun o' j => ⟨.inl, fun d => d.elim id fun d => absurd rfl d.1⟩

/-- A record changes, and nobody starts or stops to wait. -/
theorem pending_note {f' : (F.setting C C').Func} {rid B B'} (hB : f.records rid = some B) (hr : f'.records = update f.records rid (some B'))
    (hx : B'.x = B.x) {o' j} (hw : B.x = .inl o' → (Waits B' o' j ↔ Waits B o' j)) : Pending f' o' j ↔ Pending f o' j := by
  unfold Pending; rw [hr]
  constructor <;> rintro ⟨rid', B₁, e, x, W⟩ <;> by_cases a : rid' = rid
  · subst a; rw [update_self] at e; obtain rfl := Option.some.inj e; exact ⟨rid', B, hB, hx ▸ x, (hw (hx ▸ x)).1 W⟩
  · rw [update_of_ne a] at e; exact ⟨rid', B₁, e, x, W⟩
  · subst a; obtain rfl := Option.some.inj (e.symm.trans hB); exact ⟨rid', B', update_self .., hx.trans x, (hw x).2 W⟩
  · exact ⟨rid', B₁, (update_of_ne a ..).trans e, x, W⟩
theorem pending_adversary (g : Given X) (h : Inv X f) (z) (hz : ¬ Terms f z) :
    Leaves (fun r => ∀ o j, Pending r.2 o j ↔ Pending f o j) (adversary X.matching z f) := by
  cases z with
  | hash z => exact leaves_map (leaves_all _ fun _ _ _ => .rfl)
  | fix k => exact fun _ _ => .rfl
  | points => exact fun _ _ => .rfl
  | «show» rid places => exact fun _ _ => .rfl
  | go i n => intro o j; dsimp only; (repeat' split) <;> rfl
  | name rid e =>
    intro o j; dsimp only
    split
    · rename_i B hB
      split_ifs
      · exact pending_note hB rfl (by rfl) fun _ => by rfl
      · rfl
    · rfl
  | spoil rid =>
    intro o j; dsimp only
    split
    · rename_i B hB
      obtain ⟨-, o, -, -, hr⟩ := h.records rid B hB
      rw [if_neg fun c => c.1 (hr ▸ g.sealed o)]
    · rfl
  | enter i n e offset =>
    simp only [adversary]
    split
    · rename_i rid r y hs hy
      split
      · rename_i B hB
        split
        · split_ifs with c
          · refine leaves_map (leaves_all _ fun u o j => pending_note hB rfl (by rfl) fun hx => ?_)
            refine and_congr_right fun a => and_congr_right fun b => and_congr_right fun _ => ?_
            exact (put_two (G := F.setting C C') (s := B.given) (i := i) (r := r) (l := j)).trans ⟨(·.2), fun w => ⟨fun (d : j = i ∧ r = o.sends) =>
              hz ⟨(rid, B, o), d.2 ▸ hs, hB, hx, a, d.1 ▸ b, by have := c.2.2; have := d.2; dsimp only; omega⟩, w⟩⟩
          · exact fun _ _ => .rfl
        · exact fun _ _ => .rfl
      · exact fun _ _ => .rfl
    · exact fun _ _ => .rfl
  | judge i n o =>
    intro o j; dsimp only
    split
    · split
      · rename_i B hB
        split
        · split_ifs
          · exact pending_note hB rfl (by rfl) fun _ => by rfl
          · rfl
        · rfl
      · rfl
    all_goals rfl

theorem pending_adv (g : Given X) (h : Inv X f) (z) (hz : ¬ Terms f z) :
    Leaves (fun r => ∀ o j, Pending r.2 o j ↔ Pending f o j) (adv X z f) := by
  rcases adv_form (X := X) z f with e | ⟨-, t, e⟩ <;> rw [e]
  · exact pending_adversary g h z hz
  · exact leaves_map (pending_adversary (f := withHid t f) g (h.hid t) z (by cases z <;> exact hz))

/-- The state after a signer has sent its terms with the private value `w`. -/
def entered (f : (F.setting C C').Func) (j : p.Party) (n : ℕ) (rid : F.Dg) (B : (F.setting C C').Record) (k : ℕ) (e offset : F.Values)
    (w : F.Index → Vec 6 Fq) (u : F.Values) : F.Values × (F.setting C C').Func :=
  let r := B.enter (f.streams B.req.prog rid) w j k (B.extend j k e) () offset u
  (r.1, { f.note rid (withPriv (update B.priv j (some w)) r.2) with stand := put f.stand j n (.going rid (k + 1)), entry := put f.entry j n none })
theorem put_put {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n a b) : put (put s i n a) i n b = put s i n b := by simp [Setting.put]
theorem put_self {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n a) : put s i n a i n = a := by simp [Setting.put]
theorem adversary_terms (g : Given X) (h : Inv X f) {j n rid B} (hn : Next f j n (rid, B, o)) (e offset w) :
    adversary X.matching (.enter j n e offset)
      { f.note rid (withPriv (update B.priv j (some w)) B) with entry := put f.entry j n (some fun _ => ()) } =
      entered f j n rid B o.sends e offset w <$> sample (unif _) := by
  obtain ⟨hs, hB, hx, ha, hj, st⟩ := hn
  obtain ⟨-, o', hx', -, hr⟩ := h.records rid B hB
  obtain rfl := Sum.inl.inj (hx'.symm.trans hx)
  have guard : j ∈ B.req.prog.preparers ∧ o'.sends ≤ B.req.prog.depth + 1 ∧ o'.sends ≤ B.stage + 1 := by
    refine ⟨by rw [hr]; exact (g.frame.roles _).1 hj, ?_, st⟩
    rw [hr]; exact Nat.le_succ_of_le (Depth.sends _ ha)
  have hs' : f.stand j n = .going rid o'.sends := hs
  simp only [adversary, Func.note, hs', put_self, update_self, put_put, update_idem]
  rw [if_pos guard]
  congr 1
  funext u
  rw [enter_withPriv hr]; rfl

end MoulinCores.Run.LateLeft
