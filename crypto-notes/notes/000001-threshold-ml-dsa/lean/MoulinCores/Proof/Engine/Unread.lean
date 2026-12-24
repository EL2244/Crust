import MoulinCores.Proof.Engine.Loose
import Common.Tools.Same

/-! # What the functionality does not read before the stream of a name is born -/
noncomputable section
namespace MoulinCores.Run.Unread
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over

/-! ## Late draws by a kernel -/
section Kernel
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {x : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_bind h fun _ e => e
theorem leaves_mono {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  rw [← bind_pure x]; exact leaves_bind h i
theorem leaves_true (x : Prog Q R α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_all {P : α → Prop} (x : Prog Q R α) (h : ∀ a, P a) : Leaves P x := leaves_mono (leaves_true x) fun a _ => h a
theorem leaves_via {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → Prog Q' R' (R z)) : Leaves P (x.via k) := by
  induction x with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact leaves_bind (leaves_true (k z)) fun b _ => ih b (h b)
theorem leaves_serve {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) :
    Leaves (fun r => P r.1) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask z f ih => exact leaves_bind (leaves_true (k z s)) fun b _ => ih b.1 (h b.1) b.2
theorem same_right {P : α → Prop} {x : Prog Q R α} {f f' : α → Prog Q R β} (h : Leaves P x) (e : ∀ a, P a → (f a).Same (f' a)) :
    (x >>= f).Same (x >>= f') := fun σ g s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves h s r hr) σ g r.2
/-- **Late draws.** If one step from a filled state is the late step followed by the filling, whole runs agree. -/
theorem serve_fill {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} (fill : τ → PMF σ) (Inv : τ → Prop)
    (keeps : ∀ x u, Inv u → Leaves (fun r => Inv r.2) (k' x u))
    (step : ∀ x u, Inv u → (sample (fill u) >>= k x).Same (k' x u >>= fun r => (r.1, ·) <$> sample (fill r.2))) (D : Prog Q R α) :
    ∀ u, Inv u → (sample (fill u) >>= fun s => Prod.fst <$> D.serve k s).Same (Prod.fst <$> D.serve k' u) := by
  induction D with
  | ret a => exact fun u _ => Prog.Same.sample_const (fill u) (pure a)
  | draw l f ih =>
    intro u hu
    refine (Prog.Same.sample_swap (fill u) l fun s b => Prod.fst <$> (f b).serve k s).trans ?_
    exact Prog.Same.right (sample l) fun b => ih b u hu
  | ask x f ih =>
    intro u hu
    have e : (sample (fill u) >>= fun s => Prod.fst <$> (Prog.ask x f).serve k s) =
        (sample (fill u) >>= k x) >>= fun r => Prod.fst <$> (f r.1).serve k r.2 := by
      rw [bind_assoc]; exact congrArg _ (funext fun s => _root_.map_bind ..)
    have e' : Prod.fst <$> (Prog.ask x f).serve k' u = k' x u >>= fun r => Prod.fst <$> (f r.1).serve k' r.2 := _root_.map_bind ..
    rw [e, e']
    refine ((step x u hu).left _).trans ?_
    rw [bind_assoc]
    refine same_right (keeps x u hu) fun r hr => ?_
    rw [bind_map_left]; exact ih r.1 r.2 hr
/-- A uniform table with one cell drawn again is uniform. -/
theorem unif_update [Fintype ι] [Fintype β] [Nonempty β] (a : ι) :
    (unif (ι → β)).bind (fun m => (unif β).map (update m a)) = unif (ι → β) := by
  let e : (ι → β) × β ≃ (ι → β) × β := ⟨fun x => (update x.1 a x.2, x.1 a), fun x => (update x.1 a x.2, x.1 a),
    fun x => by simp, fun x => by simp⟩
  refine ext_mean fun φ => ?_
  have := mean_unif_equiv e fun x => φ x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_bind, mean_map, mean_const, e, Equiv.coe_fn_mk] using this
theorem same_update [Fintype ι] [Fintype β] [Nonempty β] (a : ι) (f : (ι → β) → Prog Q R α) :
    (sample (unif (ι → β)) >>= f).Same (sample (unif β) >>= fun b => sample (unif (ι → β)) >>= fun m => f (update m a b)) := by
  conv => enter [1]; rw [← unif_update a]
  refine (Prog.Same.sample_bind _ _ _).trans ((Prog.Same.right _ fun m => Prog.Same.sample_map _ _ _).trans ?_)
  exact Prog.Same.sample_swap _ _ fun m b => f (update m a b)
end Kernel

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C')
/-- The stream of the name has been drawn. -/
def Born (f : (F.setting C C').Func) (rid : F.Dg) : Prop :=
  ∃ B o, f.records rid = some B ∧ B.x = .inl o ∧ if o.program = .attempts then ¬ Unsent B o else B.Joined
/-- Records hold the requests of their inputs, the known streams are named, and a run goes on only in a record that all have joined. -/
structure Inv (f : (F.setting C C').Func) : Prop where
  records : ∀ rid B, f.records rid = some B → f.known.isSome ∧ ∃ o : F.Order, B.x = .inl o ∧ o.size ≤ F.most ∧ B.req = o.request (X.layout o)
  salt : ∀ j, f.salt j ≠ none → f.known.isSome ∧ j ∉ C
  joined : ∀ j m rid, f.stand j m = .joined rid → ∃ B, f.records rid = some B
  going : ∀ j m rid r, f.stand j m = .going rid r → ∃ B, f.records rid = some B ∧ B.Joined
/-- The state with other hidden streams. -/
abbrev withHid (t : F.Dg → F.Sources × F.Values) (f : (F.setting C C').Func) : (F.setting C C').Func := { f with hid := t }
/-- The call is the first entry of a signer's terms in its batch. -/
def FirstTerms (f : (F.setting C C').Func) : (F.setting C C').Adv → Prop
  | .enter j m .. => ∃ y, Next f j m y ∧ Unsent y.2.1 y.2.2
  | _ => False
variable {X}
theorem inv_first (t) : Inv X (first t) := ⟨nofun, fun _ h => absurd rfl h, nofun, nofun⟩
theorem Inv.hid {f} (h : Inv X f) (t) : Inv X (withHid t f) := ⟨h.1, h.2, h.3, h.4⟩
theorem born_hid {f : (F.setting C C').Func} {t rid} : Born (withHid t f) rid ↔ Born f rid := Iff.rfl

theorem user_hid (c : (F.setting C C').User) (hc : ∀ i n l, c ≠ .peek i n l) (f t) :
    user X.profile c (withHid t f) = (fun r => (r.1, withHid t r.2)) <$> user X.profile c f := by
  cases c with
  | peek i n l => exact absurd rfl (hc i n l)
  | draw i => simp only [user]; split_ifs <;> simp only [Functor.map_map, map_pure]
  | start i x priv =>
    simp only [user]
    split
    · rfl
    · split_ifs
      · simp only [_root_.map_bind, map_pure]
        refine congrArg _ (funext fun rid => congrArg _ ?_)
        split_ifs <;> rfl
      · rfl
  | _ => rfl

/-! ## The roles of the places -/
section Roles
variable {o : F.Order} {L : F.Layout C C'} {x : F.Spot}
theorem role_sum {S a w c b} (h : (o.program' L).role x = .sum S a w c b) : (o.program' L).round x = o.sends ∧ S = p.signers o.crew := by
  have h' : o.role L x = .sum S a w c b := h
  refine ⟨show (match o.role L x with | .idle => 0 | _ => o.round x) = o.sends by
    rw [h']; cases x <;> simp only [Order.role] at h' <;> split_ifs at h' <;> rfl, ?_⟩
  cases x <;> simp only [Order.role] at h' <;> split_ifs at h'
  exact (Role.sum.inj h').1.symm
theorem role_note {j a} (h : (o.program' L).role x = .note j a) : (o.program' L).round x = o.sends ∧ j ∈ p.signers o.crew := by
  have h' : o.role L x = .note j a := h
  refine ⟨show (match o.role L x with | .idle => 0 | _ => o.round x) = o.sends by
    rw [h']; cases x <;> simp only [Order.role] at h' <;> split_ifs at h' <;> rfl, ?_⟩
  cases x <;> simp only [Order.role] at h' <;> split_ifs at h' with c
  exact (Role.note.inj h').1 ▸ c.2
theorem role_opened {S φ how} (h : (o.program' L).role x = .opened S φ how) : o.program ≠ .attempts := fun e => by
  have h' : o.role L x = .opened S φ how := h
  cases x <;> simp only [Order.role] at h' <;> split_ifs at h' with c <;> exact absurd (c.1.symm.trans e) nofun
theorem sends_pos : 1 ≤ o.sends := Nat.le_add_left ..
theorem sends_le (ha : o.program = .attempts) : o.sends ≤ o.depth := by
  unfold Order.depth; rw [ha]
  exact (le_max_right _ _).trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _))
end Roles

/-- An entry with no sum and no note reads no hidden stream. -/
theorem enter_unread {G : Setting} [G.Chosen] (B : G.Record) {t t' : G.Sets → G.Stream} (e : ∀ U, U ≠ G.plus → t U = t' U) (x i r v y offset u)
    (hs : ∀ z S a w c b, B.req.prog.role z = .sum S a w c b → ¬ (B.req.prog.round z = r ∧ i ∈ S))
    (hn : ∀ z a, B.req.prog.role z = .note i a → B.req.prog.round z ≠ r) :
    B.enter t x i r v y offset u = B.enter t' x i r v y offset u := by
  have truth (z : G.Place) (value) (hz : B.req.prog.role z = .input i value) (hi : i ∈ G.plus.1) :
      B.req.prog.truth (B.hand t) (fun _ => x) v z = B.req.prog.truth (B.hand t') (fun _ => x) v z := by
    have a : Program.held i t = Program.held i t' := funext fun U => by
      unfold Program.held; split_ifs with c
      · rfl
      · rw [e U fun h => c (h ▸ hi)]
    have b : (without i fun U => (G.kind (G.sort z)).up (B.req.prog.mask z (t U))) =
        without i fun U => (G.kind (G.sort z)).up (B.req.prog.mask z (t' U)) := funext fun U => by
      unfold without; split_ifs with c
      · rfl
      · dsimp only; rw [e U fun h => c (h ▸ hi)]
    simp only [Program.truth, Program.masked, hz, Program.own, Record.hand, a, b, Program.mine]
  unfold Record.enter
  refine Prod.ext (funext fun z => ?_) ?_
  · dsimp only
    split
    · rename_i h; rw [if_neg (hs z _ _ _ _ _ h), if_neg (hs z _ _ _ _ _ h)]
    · split_ifs with c
      · split
        · rename_i j value h
          split_ifs with d
          · rw [truth z value (d.1 ▸ h) d.2]
          · rfl
        · rename_i j value h
          split_ifs with d
          · exact absurd c (hn z value (d ▸ h))
          · rfl
        · rfl
      · rfl
  · dsimp only
    congr 1
    · funext z
      split
      · rename_i h; rw [if_neg (hs z _ _ _ _ _ h), if_neg (hs z _ _ _ _ _ h)]
      · rfl
    · funext z
      congr 1
      split_ifs with c
      · split
        · rename_i j value h
          split_ifs with d
          · rw [truth z value (d.1 ▸ h) d.2]
          · rfl
        · rename_i j value h
          split_ifs with d
          · exact absurd c (hn z value (d ▸ h))
          · rfl
        · rfl
      · rfl

theorem streams_off {f : (F.setting C C').Func} (h : f.known.isSome) (t rid) {P} (U) (hU : U ≠ C') :
    (withHid t f).streams P rid U = f.streams P rid U := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  simp only [Func.streams, pick, plus_eq, hk, Option.getD_some, if_neg hU]
theorem streams_born {f : (F.setting C C').Func} {t rid P} (h : t rid = f.hid rid) : (withHid t f).streams P rid = f.streams P rid := by
  unfold Func.streams
  cases hk : f.known <;> simp only [h, Option.getD_none, Option.getD_some]
theorem honest_signer (g : Given X) (c : p.Crew) : ∃ j ∈ p.signers c, j ∉ C ∧ j ∈ F.preparers c := by
  have a := card_le_card (show C ⊆ C'.1 from g.setting.within)
  have b := g.profile.sizes
  obtain ⟨j, hj, hc⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := p.signers c) (by rw [b.2.2 c]; have := C'.2; omega)
  exact ⟨j, hj, hc, (g.frame.roles c).1 hj⟩
/-- No pass before a signer has sent its terms. -/
theorem not_allows (g : Given X) {B : (F.setting C C').Record} {o : F.Order} (hr : B.req = o.request (X.layout o)) (ha : o.program = .attempts)
    (hu : Unsent B o) (t x e) : ¬ B.Allows t x e := fun h => by
  obtain ⟨j, a, b, c⟩ := honest_signer g o.crew
  obtain ⟨e', he, -⟩ := h.2.2.2.1 j (by rw [hr]; exact c) b o.sends sends_pos (by
    rw [hr]; exact Nat.le_succ_of_le (Depth.sends _ ha))
  rw [hu j a] at he; cases he
theorem unborn {f : (F.setting C C').Func} {rid B} {o : F.Order} (hB : f.records rid = some B) (hx : B.x = .inl o) (hj : B.Joined)
    (h : ¬ Born f rid) : o.program = .attempts ∧ Unsent B o := by
  by_contra c
  refine h ⟨B, o, hB, hx, ?_⟩
  split_ifs with a
  · exact fun u => c ⟨a, u⟩
  · exact hj

/-- **Before its birth the stream of a name is not read.** -/
theorem adversary_hid (g : Given X) {f} (h : Inv X f) {t} (ht : ∀ rid, Born f rid → t rid = f.hid rid) (z) (hz : ¬ FirstTerms f z)
    (ns : ∀ rid places, z ≠ .show rid places) :
    adversary X.matching z (withHid t f) = (fun r => (r.1, withHid t r.2)) <$> adversary X.matching z f := by
  cases z with
  | hash z => simp only [adversary, Functor.map_map]
  | fix k => rfl
  | points => rfl
  | go i n => simp only [adversary, map_pure]; congr 2; (repeat' split) <;> rfl
  | name rid e => simp only [adversary, map_pure]; congr 2; (repeat' split) <;> rfl
  | «show» rid places => exact absurd rfl (ns rid places)
  | enter i n e offset =>
    simp only [adversary]
    split
    · rename_i rid r y hs hy
      split
      · rename_i B hB
        split
        · split_ifs with c
          · simp only [Functor.map_map]
            by_cases b : Born f rid
            · rw [streams_born (ht rid b)]; rfl
            · obtain ⟨hk, o, hx, -, hr⟩ := h.records rid B hB
              obtain ⟨B', hB', hj⟩ := h.going i n rid r hs
              obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
              obtain ⟨a, u⟩ := unborn hB hx hj b
              have no : ¬ (r = o.sends ∧ i ∈ p.signers o.crew) := fun d =>
                hz ⟨(rid, B', o), ⟨d.1 ▸ hs, hB, hx, a, d.2, by have := c.2.2; have := d.1; dsimp only; omega⟩, u⟩
              congr 1
              funext u
              rw [enter_unread B' (streams_off hk t rid) _ i r _ _ offset u (fun z S _ _ _ _ e d => by
                  rw [hr] at e d; obtain ⟨e₁, rfl⟩ := role_sum e; exact no ⟨d.1.symm.trans e₁, d.2⟩)
                fun z _ e d => by rw [hr] at e d; exact no ⟨d.symm.trans (role_note e).1, (role_note e).2⟩]
              rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | spoil rid =>
    simp only [adversary, map_pure]
    congr 1
    split
    · rename_i B hB
      obtain ⟨-, o, -, -, hr⟩ := h.records rid B hB
      rw [if_neg fun c => c.1 (hr ▸ g.sealed o), if_neg fun c => c.1 (hr ▸ g.sealed o)]
    · rfl
  | judge i n o =>
    simp only [adversary, map_pure]
    congr 2
    split
    · rename_i rid r g' e got y hs
      split
      · rename_i B hB
        split
        · by_cases b : Born f rid
          · rw [streams_born (ht rid b)]; split_ifs <;> rfl
          · obtain ⟨hk, o, hx, -, hr⟩ := h.records rid B hB
            obtain ⟨B', hB', hj⟩ := h.going i n rid r hs
            obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
            obtain ⟨a, u⟩ := unborn hB hx hj b
            rw [if_neg fun c => not_allows g hr a u _ _ _ c.1, if_neg fun c => not_allows g hr a u _ _ _ c.1]
        · rfl
      · rfl
    all_goals rfl

/-! ## The side with fixed values at loose places -/
theorem fitted_eq (f : (F.setting C C').Func) (i n) : fitted f i n = withHid (fitted f i n).hid f := by unfold fitted; split <;> rfl
/-- A call is answered as by the functionality, or as by it on other hidden streams, which the state then drops. -/
theorem adv_form (z) (f : (F.setting C C').Func) : adv X z f = adversary X.matching z f ∨ ((∃ rid places, z = .show rid places) ∨ ∃ i n o, z = .judge i n o) ∧
    ∃ t, adv X z f = (fun r => (r.1, withHid f.hid r.2)) <$> adversary X.matching z (withHid t f) := by
  cases z
  case «show» rid places => exact .inr ⟨.inl ⟨_, _, rfl⟩, _, rfl⟩
  case judge i n o => exact .inr ⟨.inr ⟨_, _, _, rfl⟩, (fitted f i n).hid, by rw [← fitted_eq]; rfl⟩
  all_goals exact .inl rfl
theorem loosened_born {f : (F.setting C C').Func} {t rid} (h : t rid = f.hid rid) (τ) : loosened (withHid t f) rid τ = loosened f rid τ := by
  unfold loosened
  rw [show (withHid t f).hid rid = f.hid rid from h]
  simp only [streams_born h]
theorem streams_at {f : (F.setting C C').Func} (t t' rid a) {P} :
    (withHid (update t rid a) f).streams P rid = (withHid (update t' rid a) f).streams P rid :=
  streams_born (f := withHid (update t' rid a) f) (t := update t rid a) ((update_self ..).trans (update_self rid a t').symm)
/-- **Before its birth the stream of a name is not read,** also by loose places. -/
theorem adv_hid (g : Given X) {f} (h : Inv X f) {t} (ht : ∀ rid, Born f rid → t rid = f.hid rid) (z) (hz : ¬ FirstTerms f z) :
    adv X z (withHid t f) = (fun r => (r.1, withHid t r.2)) <$> adv X z f := by
  cases z
  case «show» rid places =>
    simp only [adv, adversary, map_pure]
    congr 2
    funext z
    split
    · rename_i B hB
      by_cases b : Born f rid
      · rw [loosened_born (ht rid b), streams_at t f.hid]
      · split_ifs with c
        · obtain ⟨hk, o, hx, -, hr⟩ := h.records rid B hB
          have a := (unborn hB hx c.1 b).1
          rcases c.2.2.2.1 with l | ⟨how, S, φ, e⟩
          · exact (truth_loosened (f := withHid t f) hk hB (congrArg (·.prog) hr) _ _ _ l).trans
              (truth_loosened hk hB (congrArg (·.prog) hr) _ _ _ l).symm
          · rw [hr] at e; exact absurd a (role_opened e)
        · rfl
    · rfl
  case judge i n o =>
    have e : adversary X.matching (.judge i n o) (fitted (withHid t f) i n) =
        (fun r => (r.1, withHid (fitted (withHid t f) i n).hid r.2)) <$> adversary X.matching (.judge i n o) (fitted f i n) := by
      rw [fitted_eq (withHid t f), fitted_eq f]
      refine adversary_hid (t := (fitted (withHid t f) i n).hid) g (h.hid (fitted f i n).hid) (fun rid b => ?_) (.judge i n o) id nofun
      have := ht rid b
      show (fitted (withHid t f) i n).hid rid = (fitted f i n).hid rid
      unfold fitted
      rw [show (withHid t f).stand = f.stand from rfl]
      split
      · rename_i rid' _ _
        by_cases a : rid = rid'
        · subst a; dsimp only; rw [update_self, update_self, loosened_born this]
        · exact ((update_of_ne a ..).trans this).trans (update_of_ne a ..).symm
      · exact this
    simp only [adv, e, Functor.map_map]
  all_goals exact adversary_hid g h ht _ hz nofun

/-! ## What the steps keep -/
/-- The invariant holds after the step, the hidden streams stay, and no name is born. -/
def Kept (X : F.Rules C C') (f f' : (F.setting C C').Func) : Prop := Inv X f' ∧ f'.hid = f.hid ∧ ∀ rid, Born f' rid ↔ Born f rid
theorem Inv.kept {f} (h : Inv X f) : Kept X f f := ⟨h, rfl, fun _ => .rfl⟩
theorem put_cases {G : Setting} {β : Type} {s : G.H → ℕ → β} {i n b j m y} (h : put s i n b j m = y) : b = y ∨ s j m = y := by
  unfold Setting.put at h
  by_cases a : j = i
  · subst a
    rw [update_self] at h
    by_cases c : m = n
    · subst c; rw [update_self] at h; exact .inl h
    · rw [update_of_ne c] at h; exact .inr h
  · rw [update_of_ne a] at h; exact .inr h
/-- A record changes, but not its input, its request or who has joined, and the states of runs change within bounds. -/
theorem Inv.note {f f' : (F.setting C C').Func} (h : Inv X f) {rid B B'} (hB : f.records rid = some B)
    (hr : f'.records = update f.records rid (some B')) (hx : B'.x = B.x) (hq : B'.req = B.req) (hj : B.Joined → B'.Joined)
    (hk : f'.known = f.known) (hs : ∀ j, f'.salt j ≠ none → f.salt j ≠ none)
    (hd : ∀ j m y, f'.stand j m = y → f.stand j m = y ∨ y = .over ∨ (∃ out, y = .passed out) ∨ y = .joined rid ∨ B'.Joined ∧ ∃ r, y = .going rid r) :
    Inv X f' := by
  have up (rid' B₀) (e : f.records rid' = some B₀) : ∃ B₁, f'.records rid' = some B₁ ∧ (B₀.Joined → B₁.Joined) := by
    rw [hr]
    by_cases a : rid' = rid
    · subst a; obtain rfl : B₀ = B := Option.some.inj (e.symm.trans hB); exact ⟨B', update_self .., hj⟩
    · exact ⟨B₀, (update_of_ne a ..).trans e, id⟩
  have now : f'.records rid = some B' := by rw [hr, update_self]
  refine ⟨fun rid' B₁ e => ?_, fun j e => hk ▸ h.salt j (hs j e), fun j m rid' e => ?_, fun j m rid' r e => ?_⟩
  · rw [hr] at e; rw [hk]
    by_cases a : rid' = rid
    · subst a; rw [update_self] at e; obtain rfl := Option.some.inj e; rw [hx, hq]; exact h.records _ _ hB
    · rw [update_of_ne a] at e; exact h.records _ _ e
  · rcases hd j m _ e with a | a | ⟨_, a⟩ | a | ⟨_, _, a⟩
    · obtain ⟨B₀, b⟩ := h.joined j m rid' a; exact (up _ _ b).imp fun _ c => c.1
    · cases a
    · cases a
    · cases a; exact ⟨_, now⟩
    · cases a
  · rcases hd j m _ e with a | a | ⟨_, a⟩ | a | ⟨c, _, a⟩
    · obtain ⟨B₀, b, c⟩ := h.going j m rid' r a; exact (up _ _ b).imp fun _ d => ⟨d.1, d.2 c⟩
    · cases a
    · cases a
    · cases a
    · cases a; exact ⟨_, now, c⟩
/-- The records stay. -/
theorem Inv.same {f f' : (F.setting C C').Func} (h : Inv X f) (hr : f'.records = f.records) (hk : f.known.isSome → f'.known.isSome)
    (hs : ∀ j, f'.salt j ≠ none → f.salt j ≠ none ∨ f'.known.isSome ∧ j ∉ C)
    (hd : ∀ j m y, f'.stand j m = y → f.stand j m = y ∨ y = .over ∨ ∃ rid B r, f.records rid = some B ∧ B.Joined ∧ y = .going rid r) :
    Inv X f' := by
  refine ⟨fun rid B e => ⟨hk (h.records rid B (hr ▸ e)).1, (h.records rid B (hr ▸ e)).2⟩, fun j e => (hs j e).elim (fun a => ⟨hk (h.salt j a).1, (h.salt j a).2⟩) id,
    fun j m rid e => ?_, fun j m rid r e => ?_⟩ <;> rw [hr]
  · rcases hd j m _ e with a | a | ⟨_, _, _, _, _, a⟩
    · exact h.joined j m rid a
    · cases a
    · cases a
  · rcases hd j m _ e with a | a | ⟨_, B, _, b, c, a⟩
    · exact h.going j m rid r a
    · cases a
    · cases a; exact ⟨B, b, c⟩
theorem born_same {f f' : (F.setting C C').Func} (hr : f'.records = f.records) (rid) : Born f' rid ↔ Born f rid := by unfold Born; rw [hr]
theorem born_off {f f' : (F.setting C C').Func} {rid B'} (hr : f'.records = update f.records rid B') {rid'} (h : rid' ≠ rid) :
    Born f' rid' ↔ Born f rid' := by unfold Born; rw [hr, update_of_ne h]
theorem born_iff {f : (F.setting C C').Func} {rid B} {o : F.Order} (hB : f.records rid = some B) (hx : B.x = .inl o) :
    Born f rid ↔ if o.program = .attempts then ¬ Unsent B o else B.Joined :=
  ⟨fun ⟨_, _, e, x, b⟩ => by
    obtain rfl := Option.some.inj (e.symm.trans hB); obtain rfl := Sum.inl.inj (x.symm.trans hx); exact b, fun b => ⟨B, o, hB, hx, b⟩⟩
theorem born_note {f f' : (F.setting C C').Func} {rid B B'} (hB : f.records rid = some B) (hr : f'.records = update f.records rid (some B'))
    (hx : B'.x = B.x) (hj : B'.Joined ↔ B.Joined) (hu : ∀ o, B.x = .inl o → o.program = .attempts → (Unsent B' o ↔ Unsent B o)) (rid') :
    Born f' rid' ↔ Born f rid' := by
  by_cases a : rid' = rid
  · subst a
    have now : f'.records rid' = some B' := by rw [hr, update_self]
    constructor
    · rintro ⟨B₁, o, e, x, c⟩
      obtain rfl := Option.some.inj (e.symm.trans now)
      refine ⟨B, o, hB, hx ▸ x, ?_⟩
      split_ifs at c ⊢ with d
      exacts [fun u => c ((hu o (hx ▸ x) d).2 u), hj.1 c]
    · rintro ⟨B₁, o, e, x, c⟩
      obtain rfl := Option.some.inj (e.symm.trans hB)
      refine ⟨B', o, now, hx.trans x, ?_⟩
      split_ifs at c ⊢ with d
      exacts [fun u => c ((hu o x d).1 u), hj.2 c]
  · exact born_off hr a

theorem adversary_kept (g : Given X) {f} (h : Inv X f) (z) (hz : ¬ FirstTerms f z) : Leaves (fun r => Kept X f r.2) (adversary X.matching z f) := by
  have fail (i n) : Kept X f { f with stand := put f.stand i n .over } :=
    ⟨h.same rfl id (fun _ => .inl) fun j m y e => (put_cases e).elim (fun a => .inr (.inl a.symm)) .inl, rfl, born_same rfl⟩
  cases z with
  | hash z => exact leaves_map (leaves_all _ fun _ => h.kept)
  | fix k => exact ⟨h.same rfl (fun _ => rfl) (fun _ => .inl) fun _ _ _ => .inl, rfl, born_same rfl⟩
  | points => exact h.kept
  | «show» rid places => exact h.kept
  | go i n =>
    show Kept X f _
    split
    · split
      · rename_i rid _ _ B hB
        split_ifs with c
        · exact ⟨h.same rfl id (fun _ => .inl) fun j m y e => (put_cases e).elim (fun a => .inr (.inr ⟨rid, B, 1, hB, c, a.symm⟩)) .inl,
            rfl, born_same rfl⟩
        · exact h.kept
      · exact h.kept
    · exact h.kept
  | name rid e =>
    show Kept X f _
    split
    · rename_i B hB
      split_ifs
      · exact ⟨h.note hB rfl rfl rfl id rfl (fun _ => id) fun _ _ _ => .inl, rfl, born_note hB rfl rfl .rfl fun _ _ _ => .rfl⟩
      · exact h.kept
    · exact h.kept
  | spoil rid =>
    show Kept X f (Prod.snd _)
    split
    · rename_i B hB
      obtain ⟨-, o, -, -, hr⟩ := h.records rid B hB
      rw [if_neg fun c => c.1 (hr ▸ g.sealed o)]; exact h.kept
    · exact h.kept
  | enter i n e offset =>
    simp only [adversary]
    split
    · rename_i rid r y hs hy
      split
      · rename_i B hB
        split
        · split_ifs with c
          · obtain ⟨B', hB', hj⟩ := h.going i n rid r hs
            obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
            refine leaves_map (leaves_all _ fun u => ⟨h.note hB rfl rfl rfl id rfl (fun _ => id) fun j m y e =>
              (put_cases e).elim (fun a => .inr (.inr (.inr (.inr ⟨hj, _, a.symm⟩)))) .inl, rfl, born_note hB rfl rfl .rfl fun o hx a => ?_⟩)
            have at2 (l) : put B'.given i r (some (B'.extend i r e)) l o.sends = none ↔ (¬ (l = i ∧ r = o.sends) ∧ B'.given l o.sends = none) := by
              unfold Setting.put
              by_cases a : l = i
              · subst a
                by_cases b : r = o.sends
                · simp [b]
                · simp [update_of_ne (Ne.symm b), b]
              · simp [update_of_ne a, a]
            refine ⟨fun u l hl => ((at2 l).1 (u l hl)).2, fun u l hl => (at2 l).2 ⟨fun d => hz ⟨(rid, B', o), ⟨d.2 ▸ hs, hB, hx, a, d.1 ▸ hl, ?_⟩, u⟩, u l hl⟩⟩
            have := c.2.2; have := d.2; dsimp only; omega
          · exact h.kept
        · exact h.kept
      · exact h.kept
    · exact h.kept
  | judge i n o =>
    show Kept X f _
    dsimp only
    split
    · split
      · rename_i B hB
        split
        · split_ifs
          · exact ⟨h.note hB rfl rfl rfl id rfl (fun _ => id) fun j m y e =>
              (put_cases e).elim (fun a => .inr (.inr (.inl ⟨_, a.symm⟩))) .inl, rfl, born_note hB rfl rfl .rfl fun _ _ _ => .rfl⟩
          · exact fail i n
        · exact fail i n
      · exact fail i n
    · exact fail i n
    · exact fail i n
    · exact h.kept
theorem adv_kept (g : Given X) {f} (h : Inv X f) (z) (hz : ¬ FirstTerms f z) : Leaves (fun r => Kept X f r.2) (adv X z f) := by
  rcases adv_form (X := X) z f with e | ⟨-, t, e⟩ <;> rw [e]
  · exact adversary_kept g h z hz
  · exact leaves_map (leaves_mono (adversary_kept g (h.hid t) z (by cases z <;> exact hz)) fun _ a => ⟨a.1.hid _, rfl, a.2.2⟩)
theorem draw_kept {f} (h : Inv X f) (i) : Leaves (fun r => Kept X f r.2) (user X.profile (.draw i) f) := by
  simp only [user]
  split_ifs with c
  · refine leaves_map (leaves_all _ fun a => ⟨h.same rfl id (fun j e => ?_) fun _ _ _ => .inl, rfl, born_same rfl⟩)
    by_cases b : j = i
    · exact .inr ⟨c.2, b ▸ c.1⟩
    · exact .inl (by simpa [update_of_ne b] using e)
  · exact h.kept
theorem Inv.store {f} (h : Inv X f) (t) : Kept X f { f with store := t } := ⟨⟨h.1, h.2, h.3, h.4⟩, rfl, fun _ => .rfl⟩
theorem Inv.entry {f} (h : Inv X f) (t) : Kept X f { f with entry := t } := ⟨⟨h.1, h.2, h.3, h.4⟩, rfl, fun _ => .rfl⟩
/-- What a start does: a refusal changes no record, and an accepted start changes one, which was not born unless all had joined. -/
def Started (X : F.Rules C C') (f : (F.setting C C').Func) (o : F.Order) (r : Option (F.Dg × ℕ) × (F.setting C C').Func) : Prop :=
  Inv X r.2 ∧ r.2.hid = f.hid ∧ match r.1 with
    | none => r.2.records = f.records
    | some b => ∃ B, r.2.records = update f.records b.1 (some B) ∧ B.x = .inl o ∧ (o.program ≠ .attempts → ¬ Born f b.1) ∧
        (o.program = .attempts → (Born r.2 b.1 ↔ Born f b.1))
theorem start_kept {f} (h : Inv X f) (i o w) :
    Leaves (Started X f o) (user X.profile (.start i (.inl o) w) f) := by
  have stay : Started X f o (none, f) := ⟨h, rfl, rfl⟩
  simp only [user]
  split
  · exact stay
  · rename_i y hy
    split_ifs with c
    · have hs : f.salt i ≠ none := by rw [c.2.1]; nofun
      have ⟨size, req⟩ : o.size ≤ F.most ∧ y = o.request (X.layout o) := by
        simp only [Rules.profile] at hy
        split_ifs at hy with d
        exact ⟨d, (Option.some.inj hy).symm⟩
      have less (j) (e : update f.salt i none j ≠ none) : f.salt j ≠ none := by
        by_cases a : j = i
        · subst a; simp at e
        · rwa [update_of_ne a] at e
      refine leaves_bind (leaves_true _) fun rid _ => ?_
      show Started X f o _
      split_ifs with d
      · cases hB : f.records rid with
        | some B =>
          rw [hB] at d
          simp only [Option.getD_some] at d ⊢
          refine ⟨h.note hB rfl rfl rfl (fun J j a b => ?_) rfl less fun j m y e =>
            (put_cases e).elim (fun a => .inr (.inr (.inr (.inl a.symm)))) .inl, rfl, _, rfl, d.1, fun a ⟨B', o', e, x, b⟩ => ?_, fun a => ?_⟩
          · by_cases e : j = i
            · subst e; simp
            · simpa [update_of_ne e] using J j a b
          · obtain rfl := Option.some.inj (e.symm.trans hB)
            obtain rfl := Sum.inl.inj (x.symm.trans d.1)
            obtain ⟨-, o', x', -, q⟩ := h.records _ _ hB
            obtain rfl := Sum.inl.inj (x'.symm.trans d.1)
            rw [if_neg a] at b
            have := b i (by rw [q, ← req]; exact c.1) (h.salt i hs).2
            rw [d.2] at this; cases this
          · refine (born_iff (B := { B with priv := update B.priv i (some w) }) (update_self rid _ f.records) d.1).trans ?_
            rw [born_iff hB d.1, if_pos a, if_pos a]; rfl
        | none =>
          simp only [Option.getD_none]
          have no : ¬ Born f rid := fun ⟨_, _, e, _⟩ => nomatch e.symm.trans hB
          refine ⟨⟨fun rid' B e => ⟨(h.salt i hs).1, ?_⟩, fun j e => h.salt j (less j e), fun j m rid' e => ?_, fun j m rid' r e => ?_⟩,
            rfl, _, rfl, rfl, fun _ => no, fun a => ⟨fun b => ?_, fun b => absurd b no⟩⟩
          · by_cases a : rid' = rid
            · subst a; obtain rfl := Option.some.inj (e.symm.trans (update_self rid' _ f.records)); exact ⟨o, rfl, size, req⟩
            · exact (h.records rid' B ((update_of_ne a ..).symm.trans e)).2
          · by_cases a : rid' = rid
            · subst a; exact ⟨_, update_self rid' _ f.records⟩
            · rcases put_cases e with b | b
              · cases b; exact absurd rfl a
              · exact (h.joined j m rid' b).imp fun _ c => (update_of_ne a ..).trans c
          · rcases put_cases e with b | b
            · cases b
            · obtain ⟨B, c, J⟩ := h.going j m rid' r b
              exact ⟨B, (update_of_ne (fun a => by subst a; cases c.symm.trans hB) ..).trans c, J⟩
          · have := (born_iff (o := o) (update_self rid _ f.records) rfl).1 b
            rw [if_pos a] at this; exact absurd (fun _ _ => rfl) this
      · exact ⟨h.same rfl id (fun j e => .inl (less j e)) fun _ _ _ => .inl, rfl, rfl⟩
    · exact stay

end MoulinCores.Run.Unread
