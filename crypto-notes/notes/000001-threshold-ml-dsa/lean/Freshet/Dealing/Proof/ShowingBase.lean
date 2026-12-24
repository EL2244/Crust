import Freshet.Dealing.Proof.ShowingSame
/-! # The showing of leaves: what the first game keeps

Once the coins of all dealers and all values of `G_draw` are drawn (`Fix.Full`), each honest dealer's packed share for
each receiver and lot is fixed (`Fix.sh`). An honest party's entry for an honest dealer then holds these shares, a party
that echoed a deal has an entry for each counted dealer (`Inv`), and the reduction notes the corrupt parties' shares of
exactly the honest dealings made (`Fix.held`). Each move of the first game keeps these facts (`host_keeps`). -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

/-- The coins of all dealers and the values of `G_draw`. -/
structure Fix (G : Setting) where (c : Fin G.U → Party G → Coins G) (d : Label G → Op → G.Bits × Op)
namespace Fix
variable (φ : Fix G)
/-- The table holds these values. -/
def Full (T : BTab G) : Prop := (∀ κ i, T (.coins κ i) = some (φ.c κ i)) ∧ ∀ e σ, T (.draw e σ) = some (φ.d e σ)
/-- The short vector and the opening of a lot. -/
def lot (κ : Fin G.U) (i : Party G) (c : Coins G) (a : Lot G) : Pair × Op :=
  (G.shape a (φ.d (κ, i, a) (c.seed a).1).1, (φ.d (κ, i, a) (c.seed a).1).2)
/-- A receiver's holding. -/
def hold (κ : Fin G.U) (i : Party G) (c : Coins G) (l : Party G) : Holding G :=
  ⟨fun a => poly (c.seed a).1 (c.seed a).2 l, fun a => if a.val < G.ks then poly (φ.lot κ i c a).2 (c.opCoef a) l else 0,
    poly c.master.1 c.master.2 l, fun v k => Locks.evalRow (c.rows v k) (G.x l),
    fun a => Packed.share (modq (φ.lot κ i c a).1.1) (c.extra a) l, []⟩
/-- The packed share at a place. -/
def sh (p : Place G) : Share G := (φ.hold p.1 p.2.1 (φ.c p.1 p.2.1) p.2.2.1).packed p.2.2.2
/-- The corrupt parties' shares of the honest dealings made. -/
def held (s : State G) : Held G := fun κ i =>
  if i ∉ G.C ∧ s.dealt κ i then some fun c b => φ.sh (κ, i, c.1, b) else none
/-- From a full table the code returns `a` and leaves the table as it is. -/
def Is (P : O G α) (a : α) : Prop := ∀ T, φ.Full T → lawWith (ro Dealing.Point.law) P T = .pure (a, T)
/-- From a full table each result of the code meets `Post`. -/
def Gives (P : O G α) (Post : α → Prop) : Prop :=
  ∀ T, φ.Full T → ∀ r ∈ (lawWith (ro Dealing.Point.law) P T).support, Post r.1
variable {φ}
theorem held_pos {s : State G} {κ : Fin G.U} {i : Party G} (hi : i ∉ G.C) (h : s.dealt κ i) :
    φ.held s κ i = some fun c b => φ.sh (κ, i, c.1, b) := if_pos ⟨hi, h⟩
theorem held_neg {s : State G} {κ : Fin G.U} {i : Party G} (h : ¬ (i ∉ G.C ∧ s.dealt κ i)) : φ.held s κ i = none := if_neg h
theorem held_congr {s s' : State G} {κ : Fin G.U} {i : Party G} (h : s.dealt κ i ↔ s'.dealt κ i) :
    φ.held s κ i = φ.held s' κ i := by
  by_cases c : i ∉ G.C ∧ s.dealt κ i
  · rw [held_pos c.1 c.2, held_pos c.1 (h.1 c.2)]
  · rw [held_neg c, held_neg fun c' => c ⟨c'.1, h.2 c'.2⟩]
theorem Full.keeps {T : BTab G} (h : φ.Full T) (P : O G α) :
    ∀ r ∈ (lawWith (ro Dealing.Point.law) P T).support, φ.Full r.2 := fun r hr =>
  ⟨fun κ i => ro_keeps _ P (h.1 κ i) r hr, fun e σ => ro_keeps _ P (h.2 e σ) r hr⟩
theorem Is.pure (a : α) : φ.Is (Pure.pure a) a := fun _ _ => rfl
theorem Is.bind {P : O G α} {K : α → O G β} {a : α} {b : β} (h : φ.Is P a) (h' : φ.Is (K a) b) : φ.Is (P >>= K) b :=
  fun T hT => by rw [lawWith_seq, h T hT, PMF.pure_bind, h' T hT]
theorem Is.each {m : ℕ} {f : Fin m → O G α} {v : Fin m → α} (h : ∀ i, φ.Is (f i) (v i)) : φ.Is (each m f) v := by
  induction m with
  | zero => rw [Subsingleton.elim v Fin.elim0]; exact .pure _
  | succ m ih =>
    rw [← Fin.cons_self_tail v]
    exact (h 0).bind ((ih (v := Fin.tail v) fun i => h i.succ).bind (.pure _))
theorem is_coins (κ : Fin G.U) (i : Party G) : φ.Is (Dealing.read (.coins κ i)) (φ.c κ i) := fun T hT => by
  rw [Dealing.read, lawWith_call, ro_some _ (hT.1 κ i)]
theorem is_draw (e : Label G) (σ : Op) : φ.Is (Dealing.read (.draw e σ)) (φ.d e σ) := fun T hT => by
  rw [Dealing.read, lawWith_call, ro_some _ (hT.2 e σ)]
theorem is_lot (κ : Fin G.U) (i : Party G) (c : Coins G) (a : Lot G) : φ.Is (Dealing.lot κ i c a) (φ.lot κ i c a) :=
  (is_draw _ _).bind (.pure _)
theorem is_holding (κ : Fin G.U) (i : Party G) (c : Coins G) (l : Party G) : φ.Is (holding κ i c l) (φ.hold κ i c l) :=
  (Is.each fun a => is_lot κ i c a).bind (.pure _)
variable {Post : β → Prop}
theorem Gives.pure {b : β} (h : Post b) : φ.Gives (Pure.pure b) Post := fun T _ r hr => by
  rw [mem_lawWith_pure.1 hr]; exact h
theorem Gives.any {P : O G α} {K : α → O G β} (h : ∀ a, φ.Gives (K a) Post) : φ.Gives (P >>= K) Post := fun T hT r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  exact h x.1 x.2 (hT.keeps P x hx) r hr
theorem Gives.map {P : O G α} {f : α → β} (h : ∀ a, Post (f a)) : φ.Gives (f <$> P) Post := by
  rw [← bind_pure_comp]; exact .any fun a => .pure (h a)
theorem Gives.is {P : O G α} {K : α → O G β} {a : α} (h : φ.Is P a) (h' : φ.Gives (K a) Post) : φ.Gives (P >>= K) Post :=
  fun T hT r hr => by
    rw [lawWith_seq, h T hT, PMF.pure_bind] at hr
    exact h' T hT r hr
theorem Gives.ite {c : Prop} [Decidable c] {P P' : O G β} (h : c → φ.Gives P Post) (h' : ¬ c → φ.Gives P' Post) :
    φ.Gives (if c then P else P') Post := by
  split
  exacts [h ‹_›, h' ‹_›]
end Fix

/-- What a process holds: the fixed shares from honest dealers that dealt, and an entry for each dealer of its deal. -/
def Holds (φ : Fix G) (dealt : Party G → Prop) (κ : Fin G.U) (l : Party G) (p : Process G) : Prop :=
  (∀ i t, i ∉ G.C → p.got i = some t → dealt i ∧ ∀ b, t.2.2.1.packed b = φ.sh (κ, i, l, b)) ∧
    ∀ d, p.deal = some d → ∀ i ∈ d.counted, p.got i ≠ none
/-- Every process holds what it should. -/
def Inv (φ : Fix G) (s : State G) : Prop := ∀ κ l, Holds φ (s.dealt κ) κ l (s.proc κ l)
variable {φ : Fix G} {s : State G} {κ : Fin G.U} {l : Party G}
theorem Inv.empty : Inv φ (State.empty : State G) := fun _ _ =>
  ⟨fun _ _ _ h => by simp [State.empty, Process.empty] at h, fun _ h => by simp [State.empty, Process.empty] at h⟩
theorem Inv.put (h : Inv φ s) {p : Process G} (hp : Holds φ (s.dealt κ) κ l p) : Inv φ (s.put κ l p) := fun κ' l' => by
  show Holds φ (s.dealt κ') κ' l' (update s.proc κ (update (s.proc κ) l p) κ' l')
  by_cases e : κ' = κ
  · subst e
    rw [update_self]
    by_cases e' : l' = l
    · subst e'; rwa [update_self]
    · rw [update_of_ne e']; exact h κ' l'
  · rw [update_of_ne e]; exact h κ' l'
/-- A new entry for a dealer. -/
theorem Holds.take {dealt : Party G → Prop} {p : Process G} (h : Holds φ dealt κ l p) {i : Party G} {t}
    (ht : i ∉ G.C → dealt i ∧ ∀ b, t.2.2.1.packed b = φ.sh (κ, i, l, b)) :
    Holds φ dealt κ l { p with got := update p.got i (some t) } := by
  refine ⟨fun j t' hj e => ?_, fun d e j hj => ?_⟩
  · change update p.got i (some t) j = some t' at e
    by_cases c : j = i
    · subst c; rw [update_self] at e; cases e; exact ht hj
    · rw [update_of_ne c] at e; exact h.1 j t' hj e
  · show update p.got i (some t) j ≠ none
    by_cases c : j = i
    · subst c; simp
    · rw [update_of_ne c]; exact h.2 d e j hj

/-- A request other than to deal keeps the invariant and the dealings made. -/
theorem act_keeps (hs : Inv φ s) (a : Rho × Mat) (x : Ask G) (hx : x ≠ .deal) :
    φ.Gives (act s κ l a x) fun r => Inv φ r.2 ∧ r.2.dealt = s.dealt := by
  cases x with
  | deal => exact absurd rfl hx
  | take i =>
    simp only [act]
    refine .ite (fun c => ?_) fun _ => .pure ⟨hs, rfl⟩
    refine .is (Fix.is_coins κ i) (.any fun o => .any fun ls => .is (Fix.Is.each fun j => Fix.is_holding κ i _ j) ?_)
    exact .any fun rt => .any fun hd => .any fun w => .pure ⟨hs.put ((hs κ l).take fun _ => ⟨c.2.1, fun _ => rfl⟩), rfl⟩
  | give i =>
    simp only [act]
    split
    · refine .ite (fun c => ?_) fun _ => .pure ⟨hs, rfl⟩
      exact .any fun hd => .any fun w => .any fun rt => .pure ⟨hs.put ((hs κ l).take fun h => absurd c.1 h), rfl⟩
    · exact .pure ⟨hs, rfl⟩
  | echoDeal d =>
    simp only [act]
    refine .pure ?_
    split
    · rename_i c
      refine ⟨hs.put ⟨(hs κ l).1, fun d' e i hi => ?_⟩, rfl⟩
      cases e
      obtain ⟨h, e⟩ := c.2.2 i hi
      exact e ▸ Option.some_ne_none _
    · exact ⟨hs, rfl⟩
  | _ =>
    simp only [act]
    repeat' first
      | (with_reducible refine Fix.Gives.ite (fun _ => ?_) fun _ => ?_)
      | (with_reducible refine Fix.Gives.any fun _ => ?_)
      | ((with_reducible refine Fix.Gives.pure ?_); first
          | exact ⟨hs, rfl⟩
          | exact ⟨hs.put (hs _ _), rfl⟩
          | (split <;> first | exact ⟨hs, rfl⟩ | exact ⟨hs.put (hs _ _), rfl⟩))
      | split
theorem host_ask (a : Rho × Mat) (sk : Party G → G.Γ.SK) (x : Ask G) :
    (Dealing.host a (.ask κ l x) s).via (below sk) = if l ∈ G.C then pure (none, s) else act s κ l a x := by
  rw [Dealing.host, via_ite, via_via]
  exact congrArg _ (via_self _)
/-- A deal: the reduction notes the corrupt parties' shares. -/
theorem deal_keeps (hs : Inv φ s) (hl : l ∉ G.C) (a : Rho × Mat) {n : Notes G} (hn : n.held = φ.held s) :
    φ.Gives (act s κ l a .deal) fun r => Inv φ r.2 ∧ (n.see (.ask κ l .deal) r.1).held = φ.held r.2 := by
  simp only [act]
  refine .ite (fun _ => .pure ⟨hs, hn⟩) fun c => ?_
  refine .is (Fix.is_coins κ l) (.any fun o => .any fun ls => .is (Fix.Is.each fun j => Fix.is_holding κ l _ j) ?_)
  refine .any fun rt => .any fun hd => .any fun w => .pure ⟨fun κ' l' => ⟨fun i t hi e => ?_, (hs κ' l').2⟩, ?_⟩
  · refine ⟨?_, ((hs κ' l').1 i t hi e).2⟩
    have := ((hs κ' l').1 i t hi e).1
    show update s.dealt κ (update (s.dealt κ) l True) κ' i
    by_cases e : κ' = κ
    · subst e
      rw [update_self]
      by_cases e' : i = l
      · subst e'; rw [update_self]; trivial
      · rwa [update_of_ne e']
    · rwa [update_of_ne e]
  · funext κ' i
    simp only [Notes.see, hn]
    by_cases e : κ' = κ
    · subst e
      rw [update_self]
      by_cases e' : i = l
      · subst e'
        rw [update_self, Fix.held_pos hl (by simp)]
        refine congrArg some (funext fun c => funext fun b => ?_)
        rw [if_pos c.2]; rfl
      · rw [update_of_ne e']; exact Fix.held_congr (by simp [update_of_ne e'])
    · rw [update_of_ne e]; exact Fix.held_congr (by simp [update_of_ne e])
/-- **Each move of the first game keeps the invariant and the notes of corrupt shares.** -/
theorem host_keeps (hs : Inv φ s) (a : Rho × Mat) (sk : Party G → G.Γ.SK) {n : Notes G} (hn : n.held = φ.held s)
    (x : Dealing.Move G) :
    φ.Gives ((Dealing.host a x s).via (below sk)) fun r => Inv φ r.2 ∧ (n.see x r.1).held = φ.held r.2 := by
  cases x with
  | call z =>
    cases z <;> simp only [Dealing.host, via_ite, via_map, via_pure] <;>
      repeat' first
        | exact Fix.Gives.pure ⟨hs, hn⟩
        | exact Fix.Gives.map fun _ => ⟨hs, hn⟩
        | (refine Fix.Gives.ite (fun _ => ?_) fun _ => ?_)
  | submit κ i sub =>
    simp only [Dealing.host, via_pure]
    refine .pure ?_
    split <;> exact ⟨hs, hn⟩
  | sign i m =>
    simp only [Dealing.host, via_ite, via_map, via_pure]
    exact .ite (fun _ => .map fun _ => ⟨hs, hn⟩) fun _ => .pure ⟨hs, hn⟩
  | ask κ l x =>
    rw [host_ask]
    by_cases hx : x = .deal
    · subst hx
      exact .ite (fun _ => .pure ⟨hs, hn⟩) fun hl => deal_keeps hs hl a hn
    · have see : ∀ y, n.see (.ask κ l x) y = n := fun y => by cases x <;> first | rfl | exact absurd rfl hx
      refine .ite (fun _ => .pure ⟨hs, by rw [see]; exact hn⟩) fun _ T hT r hr => ?_
      obtain ⟨h1, h2⟩ := act_keeps hs a x hx T hT r hr
      refine ⟨h1, ?_⟩
      rw [see, hn]; funext κ' i; exact Fix.held_congr (by rw [h2])
/-- The reply to a request for the spares. -/
theorem is_spares (a : Rho × Mat) {d : Deal G} (h : (s.proc κ l).deal = some d) (hd : s.HoldsDeal κ l d) :
    φ.Is (act s κ l a .spares) (some fun i b => if i ∉ G.C ∧ d.Spare i b then
      some ((φ.lot κ i (φ.c κ i) b).1, (φ.lot κ i (φ.c κ i) b).2, ((φ.c κ i).seed b).1) else none, s) := by
  simp only [act, h, if_pos hd]
  refine (Fix.Is.each fun i => Fix.Is.each fun b => ?_).bind (.pure _)
  split
  · exact (Fix.is_coins κ i).bind ((Fix.is_lot κ i _ b).bind (.pure _))
  · exact .pure _
end Freshet.Dealing.Showing
