import Refine.Freshet.Proof.Links.Deal
/-! # One move on the vault -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open _root_.RangeKeys (leaves_any leaves_map leaves_bind leaves_mono)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Whole.Frame Hid
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {m : Dealing.State Y.G} {s : State Y} {grp : prepare.shape.Group}
  {g : Group} {L : List Input} {lv : Fin Y.U → Bytes} {t t' : Kept Y} {v v' : Vault Y} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {c : Ask} {x : Local}

def hid (g : Group) (κ : Fin Y.U) (l : Party Y) (R : Fresh Y) (t : Kept Y) (x : Local) (c : Ask) (v : Served Y) : Kept Y := { v.2.2.2.2 with
  hall := t.hall.leave id .gone κ l v.1 c
  notes := update t.notes κ (update (t.notes κ) l (wiped ((t.notes κ l).after g l R v.2.2.2.1 x c v.1 (replyOf v.2.1))))
  signed := (signedOf v.2.1).toList.map (l, ·) ++ t.signed }
theorem masked_ask {pub mb} (hm : t.members = some mb) (h : ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits)) : masked a pub (.ask κ l c) t =
    sample (Fresh.law Y) >>= fun R => let x := t.hall.enter id .idle .gone κ l c
      covers (Y.group mb a) κ l R t x c >>= fun v => if ¬ t.hall.Admits κ c v.1 then pure ((none, none), t) else
        (fun said => ((said, v.2.2.1), hid (Y.group mb a) κ l R t x c v)) <$> up (signed (askSign l) v.2.1) := by
  rw [masked]
  simp only [hm, if_neg h]
  refine congrArg _ (funext fun R => congrArg _ (funext fun ⟨x', r, more, got, t'⟩ => ?_))
  rcases r with _ | _ | ⟨_, _ | _⟩ <;> rfl
theorem hid_strip {R' sv} (h : Deals x c sv.1 → R'.seed = R.seed ∧ R'.grain = R.grain ∧ R'.leaf = R.leaf) :
    hid g κ l R' (strip t) (stripL (Y := Y) x) c (stripV sv) = strip (Frame.relayed g κ l R t x c sv) := by
  have : update (strip t).notes κ (update ((strip t).notes κ) l (wiped (((strip t).notes κ l).after g l R' sv.2.2.2.1 (stripL (Y := Y) x) c (stripL (Y := Y) sv.1) (replyOf sv.2.1)))) =
      fun κ' j => stripN ((Frame.relayed g κ l R t x c sv).notes κ' j) := funext₂ fun κ' j => by
    by_cases e : (κ', j) = (κ, l)
    · cases e; rw [update_at, relayed_notes]; exact after_strip _ _ _ h
    · rw [update_away _ _ e, relayed_away e]; rfl
  exact congrArg₂ (fun H N => ({ sv.2.2.2.2 with hall := H, notes := N, signed := _ } : Kept Y)) leave_strip this
variable (a) in
def Kept' (s : State Y) (L : List Input) (t : Kept Y) (v : Vault Y) : Prop := ∃ lv, ∀ g, (∀ grp ∈ s.group, g = groupOf Y a grp) → Holds g L lv t v
variable (a) in
/-- What a move leaves, if the vault holds and the reduction goes on. -/
def After (s : State Y) (L : List Input) (t : Kept Y) (v : Vault Y) (y : Move Y) (t' : Kept Y) (v' : Vault Y) : Prop :=
  (∀ κ l c, y = .ask κ l c → ∀ grp ∈ s.group, l ∉ Y.C → c.Fits → Genuine (groupOf Y a grp) (t.notes κ) l (t.hall.enter id .idle .gone κ l c) c) ∧
  (∀ L', L ⊆ L' → ((∃ κ l c, y = .ask κ l c) → (t'.hall.pool.getLast?.toList.flatMap fun e => lifeOf Y.O e.2) ⊆ L') → Kept' a s L' t' v') ∧
    v'.tried = triedBy y ++ v.tried ∧ Early t t' v
variable (a) in
def Both (s : State Y) (L : List Input) (t : Kept Y) (v : Vault Y) (y : Move Y) (r : (y.Reply × Kept Y) × Dealing.State Y.G)
    (w : ((y.Reply × Kept Y) × Dealing.State Y.G) × Vault Y) : Prop :=
  w.2.Broken ∨ r.1.2.Stopped ∨ w.1 = ((r.1.1, strip r.1.2), r.2) ∧ After a s L t v y r.1.2 w.2
theorem drawn_all (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) (hf : c.Fits) (H : Holds (groupOf Y a grp) L lv t v) (nf : ¬ Faulty Y.O L)
    (ls : Listed (groupOf Y a grp) L t.notes) (ask : asked (groupOf Y a grp) (t.notes κ) κ l (t.hall.enter id .idle .gone κ l c) c ⊆ L) :
    Drawn T a k m (groupOf Y a grp) L t v κ l (t.hall.enter id .idle .gone κ l c) c := by
  by_cases hc : Later c
  swap
  · cases c <;> try exact (hc trivial).elim
    · exact drawn_hello H rfl
    · exact drawn_join h hg hl H nf (ask (by rw [asked]; exact List.mem_cons_self))
  rw [enter_later hc] at ask ⊢
  have S := side (κ := κ) h hg hl
  by_cases o : Offered (t.hall.proc κ l) c
  swap
  · exact drawn_quiet fun R => quiet_off H hc rfl (fun z e => by rw [e] at S; exact S) o
  generalize hx : t.hall.proc κ l = x at o S ask
  cases x <;> cases c <;> try first | exact o.elim | exact hc.elim
  · exact drawn_deal h hg hl H nf ls hx ask
  · exact drawn_quiet fun R => quiet_take h hg hl H nf ls hx S ask
  · exact drawn_quiet fun R => quiet_check H hx
  · exact drawn_quiet fun R => quiet_echo H hx S
  · exact drawn_quiet fun R => quiet_spares h.ok rfl hl H hx S
  · exact drawn_quiet fun R => quiet_show h hg hl H hx
  · exact drawn_quiet fun R => quiet_plan H hx S
  · exact drawn_quiet fun R => quiet_open h.ok rfl hl H hx S
  · exact drawn_quiet fun R => quiet_vouch h.ok hl H hx hf S
  all_goals exact drawn_quiet fun R => quiet_voter H hc hx
omit [Lock] in
theorem bind_tag {α β γ : Type} (p : PMF α) (q : α → PMF β) (f : α → β → PMF γ) :
    (p.bind fun x => (q x).bind (f x)) = (p.bind fun x => (q x).map (x, ·)).bind fun r => f r.1 r.2 := by
  simp only [PMF.bind_bind, PMF.bind_map]; rfl
theorem both_still {y : Move Y} {pub} (K : Kept' a s L t v) (ny : ∀ κ l c, y ≠ .ask κ l c) (tr : triedBy y = [])
    (e : masked a pub y (strip t) = up ((fun r => (r.1, strip r.2)) <$> relay a pub y t)) (same : Leaves (fun r => r.2.hall = t.hall ∧ r.2.notes = t.notes) (relay a pub y t)) :
    Coupled (Both a s L t v y) 1 0 (below T a k (relay a pub y t) m) (above T a k (masked a pub y (strip t)) m v) := by
  rw [e, above_up, below_map, PMF.map_comp]
  refine coupled_fun fun r hr w hw => ?_
  obtain ⟨e1, e2⟩ := below_leaves same r hr
  obtain ⟨lv, K⟩ := K
  rw [(PMF.mem_support_pure_iff ..).1 hw]
  exact .inr (.inr ⟨rfl, fun _ _ _ e => (ny _ _ _ e).elim, fun L' s _ => ⟨lv, fun g c => ((K g c).mono s).same e1 e2⟩, by rw [tr]; rfl, early_same e2⟩)
theorem both {y : Move Y} (h : Rel T a k s t m) (K : Kept' a s L t v) (nf : ¬ Faulty Y.O L) (ls : ∀ grp ∈ s.group, Listed (groupOf Y a grp) L t.notes)
    (ask : ∀ κ l c, y = .ask κ l c → l ∉ Y.C → ∀ grp ∈ s.group, asked (groupOf Y a grp) (t.notes κ) κ l (t.hall.enter id .idle .gone κ l c) c ⊆ L) :
    Coupled (Both a s L t v y) 1 0 (below T a k (relay a (fun i => (k i).1) y t) m) (above T a k (masked a (fun i => (k i).1) y (strip t)) m v) := by
  cases y with
  | point z =>
    refine both_still K nofun rfl (congrArg up ?_) ?_ <;> rw [relay]
    · rw [relay]; exact comm_ite (fun _ => by rw [Functor.map_map]) fun _ => rfl
    · split; exacts [leaves_map _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  | parcel κ i l pc =>
    refine both_still K nofun rfl (congrArg up ?_) ?_ <;> rw [relay]
    · rw [relay, show (strip t).members = t.members from rfl]
      split
      swap; · rfl
      simp only [show ((strip t).notes κ l).seeds = veil (t.notes κ l).seeds from rfl, ne_eq, veil_nil]
      refine comm_ite (fun c => ?_) fun _ => rfl
      have sd : ((strip t).notes κ l).seeds[i.val]! = (t.notes κ l).seeds[i.val]! := veil_at fun d => (fair_iff i).1 d c.1
      rw [show (veil (t.notes κ l).seeds)[i.val]! = _ from sd]
      refine comm_bind fun _ => comm_bind fun _ => ?_
      unfold rootOf; rw [sd]; rfl
    · split
      · split; exacts [leaves_any _ fun _ => leaves_any _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
      · exact ⟨rfl, rfl⟩
  | enrol keys =>
    refine both_still K nofun rfl (congrArg up ?_) ?_ <;> rw [relay]
    · rw [relay, show (strip t).members = t.members from rfl]
      split
      · split <;> rfl
      · rfl
    · split
      · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  | sign i b =>
    refine both_still K nofun rfl (congrArg up ?_) ?_ <;> rw [relay]
    · rw [relay]; exact comm_ite (fun _ => by rw [Functor.map_map]; rfl) fun _ => rfl
    · split; exacts [leaves_map _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  | guess x =>
    rw [masked, above_map, above_keep, vault, Fix.pure, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure (Classical.or_iff_not_imp_left.2 fun b => .inr ⟨rfl, nofun, fun L' s _ => K.imp fun lv K g c => ?_, rfl, early_same rfl⟩)
    exact { (K g c).mono s with
      whole := b
      loc := fun κ l => ⟨((K g c).loc κ l).1.keep (fun _ _ => id) ⟨rfl, fun _ => id⟩ fun _ => id, ((K g c).loc κ l).2⟩
      unhit := fun κ l y hy j hj z hz u hu => (List.mem_cons.1 hu).elim
        (fun e d => b (.inr (.inr (.inr (.inl (.inr ⟨κ, l, y, hy, j, hj, z, hz, e ▸ d⟩)))))) ((K g c).unhit κ l y hy j hj z hz u) }
  | ask κ l c =>
    have mem := h.members
    have idle (n : ∀ grp ∈ s.group, l ∉ Y.C → ¬ c.Fits) : Both a s L t v (.ask κ l c) (((none, none), t), m) ((((none, none), strip t), m), v) :=
      .inr (.inr ⟨rfl, by rintro _ _ _ ⟨⟩ grp a b d; exact (n grp a b d).elim, fun L' s _ => K.imp fun lv K g c => (K g c).mono s, rfl, early_same rfl⟩)
    cases hg : s.group with
    | none =>
      rw [hg] at mem
      rw [relay, masked, show (strip t).members = t.members from rfl, ← mem]
      exact Coupled.pure (idle (hg ▸ nofun))
    | some grp =>
    rw [hg] at mem
    by_cases hc : l ∈ Y.C ∨ ¬ c.Fits
    · rw [relay, masked, show (strip t).members = t.members from rfl, ← mem]
      simp only [Option.map_some]
      rw [if_pos (.inr hc), if_pos (.inr hc)]
      exact Coupled.pure (idle fun _ _ a => hc.resolve_left a)
    obtain ⟨hl, hf⟩ := not_or.1 hc
    obtain ⟨lv, K⟩ := K
    have H := K _ fun _ e => by cases hg.symm.trans e; rfl
    have run : ¬ (t.Stopped ∨ l ∈ Y.C ∨ ¬ c.Fits) := fun d => d.elim h.running hc
    rw [relay_ask mem.symm run, masked_ask (t := strip t) mem.symm run, below_bind, above_bind, below_sample, above_sample, PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def, below_bind, above_bind, show (strip t).hall = stripH t.hall from rfl, enter_strip]
    rw [bind_tag, bind_tag]
    refine ((drawn_all h hg hl (not_not.1 hf) H nf (ls _ hg) (ask _ _ _ rfl hl _ hg)).bind fun ⟨R, sv, m'⟩ ⟨R', w⟩ r => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
    rcases r with b | ⟨lt, st⟩ | ⟨tr, gen, r⟩
    · refine Coupled.of_forall _ fun u hu _ => .inl ?_
      split at hu
      · rw [(PMF.mem_support_pure_iff ..).1 hu]; exact b
      · rw [above_map, above_up, PMF.map_comp, PMF.mem_support_map_iff] at hu
        obtain ⟨_, -, rfl⟩ := hu; exact b
    · refine coupled_left _ fun u hu _ => .inr (.inl ?_)
      rw [if_neg (not_not.2 (admits_later lt ..)), below_map, PMF.mem_support_map_iff] at hu
      obtain ⟨_, -, rfl⟩ := hu; exact st
    have sole (g) (c : ∀ grp ∈ s.group, g = groupOf Y a grp) := c grp hg
    have gen' : ∀ κ' l' c', Move.ask κ l c = .ask κ' l' c' → ∀ grp ∈ s.group, l' ∉ Y.C → c'.Fits →
        Genuine (groupOf Y a grp) (t.notes κ') l' (t.hall.enter id .idle .gone κ' l' c') c' := by
      rintro _ _ _ ⟨⟩ _ e _ _
      cases hg.symm.trans e; exact gen
    split at r
    · rename_i ad
      obtain ⟨e, rr, post, -, early⟩ := r
      obtain ⟨w, v'⟩ := w
      obtain rfl : w = _ := e
      dsimp only
      rw [if_neg (not_not.2 ad), if_neg (show ¬¬(stripH t.hall).Admits κ c (stripV sv).1 from not_not.2 (admits_strip.2 ad)), below_map, above_map, above_up, PMF.map_comp]
      refine ((Coupled.refl _).mono (fun x _ e => ?_) le_rfl le_rfl).map
      subst e
      exact .inr (.inr ⟨by rw [Function.comp, hid_strip rr]; rfl, gen', fun L' s n => (post L' s (n ⟨_, _, _, rfl⟩)).imp fun lv H g c => sole g c ▸ H, tr, early⟩)
    · rename_i ad
      obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := w
      obtain ⟨ad', rfl, rfl⟩ := r
      rw [if_pos ad, if_pos (by exact ad')]
      exact Coupled.pure (.inr (.inr ⟨rfl, gen', fun L' s _ => ⟨lv, fun g c => (K g c).mono s⟩, rfl, early_same rfl⟩))

end Refine.Freshet.Whole.Links
