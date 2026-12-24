import Refine.Nilas.Proof.Seeded.BoxEndTables
/-! # The second late world is at most the ideal box: the moves -/
noncomputable section
namespace Refine.Nilas.Seeded.End
open Common Common.Hop Rust Classical Function Refine.Nilas.Code
open scoped ENNReal
variable {weak : Bool} {K : ℕ}
local instance (priority := high) : DecidableEq (ZL K) := fun a b => propDecidable (a = b)

/-- A share with its hedge left open. -/
def blank (e : ℕ × Bytes × Fresh) : ℕ × Bytes × (Dig → Fresh) := (e.1, e.2.1, patch e.2.2)
structure St (s : SL K) (d : Desk) (N : Names) : Prop where
  shares : s.1.desk.shares.map blank = d.shares.map blank
  le : d.shares.length ≤ K
  nonces : s.1.desk.nonces = d.nonces
  shown : s.1.desk.shown = d.shown
  names1 : flat s.1.names = N false
  names2 : flat s.2 = N true
  hedges : ∀ e ∈ s.1.hedges, lookup (N true) e.1 = some e.2
  runs : ∀ ℓ, ∀ h ∈ d.shown, d.Under h ℓ → ℓ ∈ s.1.hedges.map (·.1)
  named1 : ∀ e ∈ N false, e.1 ∈ d.shown
  named2 : ∀ e ∈ N true, ∃ h ∈ d.shown, d.Under h e.1
variable (weak) in
abbrev Bo (s : SL K) (T : Tab (VL K)) (d : Desk) (N : Names) (U : TR) : Prop :=
  St s d N ∧ Tb weak T U d.shares d.nonces (N false) (N true)
variable (weak) in
def Both (s : SL K × Tab (VL K)) (t : (Desk × Names) × TR) : Prop := Bo weak s.1 s.2 t.1.1 t.1.2 t.2
variable (weak) in
abbrev After {α : Type} (a : (α × SL K) × Tab (VL K)) (b : (α × Desk × Names) × TR) : Prop :=
  a.1.1 = b.1.1 ∧ Both weak (a.1.2, a.2) (b.1.2, b.2)
abbrev νR : (z : Own) → PMF Fresh := fun _ => unif Fresh

section Desks
variable {a b : Desk} (e : a.shares.map blank = b.shares.map blank)
include e
theorem length_eq : a.shares.length = b.shares.length := by simpa using congrArg List.length e
theorem under_eq : a.Under = b.Under := by
  funext h ℓ
  have := congrArg (fun l => (l[ℓ]?).map (·.1)) e
  simp only [List.getElem?_map, Option.map_map] at this
  have k (d : Desk) : d.Under h ℓ ↔ (d.shares[ℓ]?).map ((·.1) ∘ blank) = some h := by
    simp [Desk.Under, blank]
  rw [k, k, this]
theorem places_eq (h : ℕ) (r : Bytes) : (∀ x ∈ a.shares, (x.1, x.2.1) ≠ (h, r)) ↔ ∀ x ∈ b.shares, (x.1, x.2.1) ≠ (h, r) := by
  have k (d : Desk) : (∀ x ∈ d.shares, (x.1, x.2.1) ≠ (h, r)) ↔ ∀ x ∈ d.shares.map blank, (x.1, x.2.1) ≠ (h, r) := by
    rw [List.forall_mem_map]; rfl
  rw [k, k, e]
theorem run_eq (h : ℕ) (r : Bytes) : (a.runAt h r).map (fun x => (x.1, patch x.2)) = (b.runAt h r).map fun x => (x.1, patch x.2) := by
  have k (d : Desk) : (d.runAt h r).map (fun x => (x.1, patch x.2)) =
      ((d.shares.map blank).zipIdx.find? fun x => x.1.1 = h ∧ x.1.2.1 = r).map fun x => (x.2, x.1.2.2) := by
    rw [List.zipIdx_map, List.find?_map, Desk.runAt, Option.map_map, Option.map_map]; rfl
  rw [k, k, e]
end Desks
theorem run_under {d : Desk} {h : ℕ} {r : Bytes} {x} (e : d.runAt h r = some x) : d.Under h x.1 := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  have := List.find?_some hy
  exact ⟨y.1, List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hy), (of_decide_eq_true this).1⟩
theorem held_false (d : Desk) (N : Names) (h : ℕ) (r : Bytes) :
    d.held N (false, h, r) = ((d.runAt h r).map fun x => (x.1, patch x.2)).map fun x => x.2 (nameOf (N true) x.1) := by
  rw [Desk.runAt, Option.map_map, Option.map_map]; rfl
theorem under_iff {d : Desk} {ℓ : ℕ} : (∃ e ∈ d.shares[ℓ]?, e.1 ∉ d.shown) ↔ ∃ h, d.Under h ℓ ∧ h ∉ d.shown :=
  ⟨fun ⟨e, a, b⟩ => ⟨e.1, ⟨e, a, rfl⟩, b⟩, fun ⟨_, ⟨e, a, b⟩, c⟩ => ⟨e, a, b ▸ c⟩⟩
theorem under_one {d : Desk} {h h' ℓ : ℕ} (a : d.Under h ℓ) (b : d.Under h' ℓ) : h = h' := by
  obtain ⟨e, a, rfl⟩ := a; obtain ⟨e', b, rfl⟩ := b; cases a.symm.trans b; rfl
theorem under_lt {d : Desk} {h ℓ : ℕ} (a : d.Under h ℓ) : ℓ < d.shares.length := by
  obtain ⟨e, a, -⟩ := a; exact (List.getElem?_eq_some_iff.1 a).1

variable {s : SL K} {T : Tab (VL K)} {d : Desk} {N : Names} {U : TR}
theorem step_spot (b : Bo weak s T d N U) (z : Spot) {c : ZL K} (hc : cellOf weak K z = c) (e : VL K c = Fresh)
    (hν : (νL K c).map (cast e) = unif Fresh) (hv : ∀ T' : Tab (VL K), view weak K T' z = (T' c).map (cast e)) :
    Cp (After weak) (lazyT (νL K) (.ask c fun y => .ret (cast e y, s)) T) (lazyT νR (.ask (.inl z) fun y => .ret (y, d, N)) U) :=
  cp_ask e hν ((hv T).symm.trans (b.2.spot z)) (fun _ => cp_pure ⟨rfl, b⟩) fun v _ =>
    cp_pure ⟨rfl, b.1, b.2.atSpot (w := some v) (v := cast e v) hc (by rw [hv, update_self]; rfl)⟩
theorem step_ask (b : Bo weak s T d N U) (z : Spot) :
    Cp (After weak) (lazyT (νL K) (hostL weak K (.ask z) s) T) (lazyT νR (idealHost weak K (.ask z) (d, N)) U) := by
  have id' : (unif Fresh).map (cast rfl) = unif Fresh := PMF.map_id _
  rcases z with ⟨_ | _, z⟩ <;> simp only [hostL, idealHost]
  · rw [← b.1.names1, find_flat]
    by_cases l : Long (place weak false) z
    swap
    · rw [if_neg l, if_neg l]
      exact step_spot b (false, z) (if_neg l) rfl id' fun T' => (if_neg l).trans (Option.map_id_apply ..).symm
    rw [if_pos l, if_pos l]
    rcases hh : holder s.1.names _ with _ | e
    · exact step_spot b (false, z) (if_pos l) rfl id' fun T' => (if_pos l).trans (Option.map_id_apply ..).symm
    simp only [Option.map_some]
    rw [held_false, ← run_eq b.1.shares]
    show Cp _ (lazyT _ (match s.1.desk.runAt e.1.val (split (place weak false) z).2 with | some (ℓ, body) => _ | none => _) _)
      (lazyT _ (Option.elim (Option.map _ (Option.map _ (s.1.desk.runAt e.1.val (split (place weak false) z).2))) _ _) _)
    rcases hr : s.1.desk.runAt e.1.val (split (place weak false) z).2 with _ | ⟨ℓ, body⟩
    · refine cp_ask (R := After weak) (V₂ := fun _ : Own => Fresh) rfl ?_ ?_ (fun _ => ?_) fun v _ => ?_
      exacts [id', (Option.map_id_apply ..).trans (b.2.own1 ..), cp_pure ⟨rfl, b⟩, cp_pure ⟨rfl, b.1, b.2.atOwn1 _ _ v⟩]
    · have sh : e.1.val ∈ d.shown := b.1.named1 (e.1.val, e.2) (b.1.names1 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hh))
      exact cp_pure ⟨congrArg (patch body) (nameOf_eq b.1.hedges (b.1.runs ℓ _ sh (under_eq b.1.shares ▸ run_under hr))), b⟩
  · rw [← b.1.names2, find_flat, show place weak true = 64 from rfl]
    by_cases l : Long 64 z
    swap
    · rw [if_neg l, if_neg l]
      exact step_spot b (true, z) (if_neg l) rfl id' fun T' => (if_neg l).trans (Option.map_id_apply ..).symm
    rw [if_pos l, if_pos l]
    rcases hh : holder s.2 _ with _ | p
    · exact step_spot b (true, z) (if_pos l) rfl id' fun T' => (if_pos l).trans (Option.map_id_apply ..).symm
    show Cp _ _ (lazyT _ (Option.elim (noted d.nonces p.1.val (split 64 z).2) _ _) _)
    have o := b.2.own2 p.1 (split 64 z).2
    rcases hn : noted d.nonces p.1.val (split 64 z).2 with _ | D <;> rw [hn] at o
    · have sh : lookup (N true) p.1.val ≠ none := fun c => lookup_none.1 c
        (b.1.names2 ▸ (mem_flat s.2 p.1).2 (List.mem_map_of_mem (List.mem_of_find?_eq_some hh)))
      refine cp_ask (R := After weak) (V₂ := fun _ : Own => Fresh) rfl ?_ ?_ (fun _ => ?_) fun v _ => ?_
      exacts [id', (Option.map_id_apply ..).trans o, cp_pure ⟨rfl, b⟩, cp_pure ⟨rfl, b.1, b.2.atOwn2 hn sh v⟩]
    · exact (lazyT_ask_some (ν := νL K) _ o).symm ▸ cp_pure ⟨rfl, b⟩

theorem step_share (b : Bo weak s T d N U) (h : ℕ) (r : Bytes) :
    Cp (After weak) (lazyT (νL K) (hostL weak K (.share h r) s) T) (lazyT νR (idealHost weak K (.share h r) (d, N)) U) := by
  have iff : s.1.desk.Share weak K h r ↔ d.Share weak K h r := by
    rw [Desk.Share, Desk.Share, length_eq b.1.shares, b.1.shown, places_eq b.1.shares]
  simp only [hostL, idealHost]
  by_cases v : d.Share weak K h r
  swap; · rw [dif_neg (mt iff.1 v), if_neg v]; exact cp_pure ⟨rfl, b⟩
  rw [dif_pos (iff.2 v), if_pos v, lazyT_ask_none _ (b.2.body h r v.2.2.2.2), lazyT_draw]
  nth_rewrite 1 [← patch_law]
  rw [PMF.bind_bind]
  refine cp_same _ fun body => cp_skip fun _ w => ?_
  rw [lazyT_draw, PMF.bind_map]
  refine cp_same _ fun n => cp_pure ⟨rfl, ?_, b.2.atShare h r body (patch body n) _ w⟩
  have old : ∀ {h' ℓ}, d.Under h' ℓ → Desk.Under { d with shares := d.shares ++ [(h, r, patch body n)] } h' ℓ :=
    fun u => u.imp fun e he => ⟨(List.getElem?_append_left (under_lt u)).trans he.1, he.2⟩
  refine ⟨?_, by simpa using v.1, b.1.nonces, b.1.shown, b.1.names1, b.1.names2, b.1.hedges, fun ℓ h' sh ⟨e, he, eh⟩ => ?_,
    b.1.named1, fun e he => (b.1.named2 e he).imp fun h' u => ⟨u.1, old u.2⟩⟩
  · simp only [List.map_append, b.1.shares, List.map_cons, blank, patch_patch]
  · by_cases l : ℓ < d.shares.length
    · exact b.1.runs ℓ h' sh ⟨e, (List.getElem?_append_left l).symm.trans he, eh⟩
    · have : e ∈ [(h, r, patch body n)] :=
        List.mem_of_getElem? ((List.getElem?_append_right (not_lt.1 l)).symm.trans he)
      obtain rfl := List.mem_singleton.1 this
      exact absurd ((show h = h' from eh) ▸ sh) v.2.2.2.1

theorem step_nonce (b : Bo weak s T d N U) (ℓ : ℕ) (r : Bytes) :
    Cp (After weak) (lazyT (νL K) (hostL weak K (.nonce ℓ r) s) T) (lazyT νR (idealHost weak K (.nonce ℓ r) (d, N)) U) := by
  have iff : s.1.desk.Nonce ℓ r ↔ d.Nonce ℓ r := by
    rw [Desk.Nonce, Desk.Nonce, under_iff, under_iff, under_eq b.1.shares, b.1.shown, b.1.nonces]
  simp only [hostL, idealHost]
  by_cases v : d.Nonce ℓ r
  swap; · rw [if_neg (mt iff.1 v), if_neg v]; exact cp_pure ⟨rfl, b⟩
  obtain ⟨h, u, sh⟩ := under_iff.1 v.1
  have l : ℓ < K := (under_lt u).trans_le b.1.le
  have unread : T (.inr (.own ⟨ℓ, l⟩ (some r))) = none := by
    rw [b.2.own2, b.2.fresh ℓ r (lookup_none.2 fun c => ?_), noted, List.find?_eq_none.2 fun e he c => ?_]
    · rfl
    · exact v.2.2 e he (Prod.ext (of_decide_eq_true c).1 (of_decide_eq_true c).2)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 c
      obtain ⟨h', sh', u'⟩ := b.1.named2 e he
      exact sh (under_one u u' ▸ sh')
  rw [if_pos (iff.2 v), if_pos v, dif_pos l]
  exact cp_draw unread fun D => cp_pure ⟨rfl, ⟨b.1.shares, b.1.le, congrArg (List.cons _) b.1.nonces, b.1.shown, b.1.names1, b.1.names2,
    b.1.hedges, b.1.runs, b.1.named1, b.1.named2⟩, b.2.atNonce ⟨ℓ, l⟩ r D⟩

theorem cp_showAll {sh no n1} (ls : List ℕ) (hls : ∀ ℓ ∈ ls, ℓ < K) {a l n2} {T : Tab (VL K)} (e : flat l = n2)
    (ha : ∀ x ∈ a, lookup n2 x.1 = some x.2) (t : Tb weak T U sh no n1 n2) :
    Cp (fun x y => flat x.1.2 = y.1 ∧ (∀ z ∈ x.1.1, lookup y.1 z.1 = some z.2) ∧ Tb weak x.2 y.2 sh no n1 y.1 ∧
        (∀ k, k ∈ a.map (·.1) ∨ k ∈ ls → k ∈ x.1.1.map (·.1)) ∧ ∀ z ∈ y.1, z ∈ n2 ∨ z.1 ∈ ls)
      (lazyT (νL K) (showL K ls a l) T) (lazyT νR (namedAll ls n2) U) := by
  induction ls generalizing a l n2 T with
  | nil => exact cp_pure ⟨e, ha, t, fun k hk => hk.elim id nofun, fun z hz => .inl hz⟩
  | cons ℓ ls ih =>
    have hl := hls ℓ List.mem_cons_self
    have ih := @ih fun j hj => hls j (List.mem_cons_of_mem _ hj)
    have keys : ∀ (v : Dig) (x : List (ℕ × Dig)), (∀ k, k ∈ (a ++ [(ℓ, v)]).map (·.1) ∨ k ∈ ls → k ∈ x.map (·.1)) →
        ∀ k, k ∈ a.map (·.1) ∨ k ∈ ℓ :: ls → k ∈ x.map (·.1) := fun v x c k hk => c k (by
      rw [List.map_append, List.mem_append]
      rcases hk with hk | hk
      · exact .inl (.inl hk)
      · exact (List.mem_cons.1 hk).imp_left fun e => .inr (by simp [e]))
    rw [showL, dif_pos hl, namedAll]
    refine cp_named (ν₁ := νL K) (c := .inr (.name ⟨ℓ, hl⟩)) rfl (PMF.map_id (unif Dig))
      ((Option.map_id_apply ..).trans (t.name2 ⟨ℓ, hl⟩)) (fun v hv => ?_) fun v hv => ?_
    · refine cp_mono (ih ((flat_old (h := ⟨ℓ, hl⟩) (e ▸ hv) v).trans e) (fun x hx => ?_) t) fun x y c =>
        ⟨c.1, c.2.1, c.2.2.1, keys v _ c.2.2.2.1, fun z hz => (c.2.2.2.2 z hz).imp_right (List.mem_cons_of_mem _)⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact ha x hx
      · rw [List.mem_singleton.1 hx]; exact hv
    · refine cp_mono (ih ((flat_new (h := ⟨ℓ, hl⟩) (e ▸ hv) v).trans (by rw [e]; rfl)) (fun x hx => ?_)
        (t.atName2 (ℓ := ⟨ℓ, hl⟩) hv v)) fun x y c => ⟨c.1, c.2.1, c.2.2.1, keys v _ c.2.2.2.1, fun z hz => ?_⟩
      · rw [lookup_new hv]
        rcases List.mem_append.1 hx with hx | hx
        · rw [if_neg fun c => by have := ha x hx; rw [c, hv] at this; cases this]; exact ha x hx
        · rw [List.mem_singleton.1 hx, if_pos rfl]; rfl
      · rcases c.2.2.2.2 z hz with k | k
        · exact (List.mem_append.1 k).imp_right fun k => by rw [List.mem_singleton.1 k]; exact List.mem_cons_self
        · exact .inr (List.mem_cons_of_mem _ k)

theorem step_show (b : Bo weak s T d N U) (h : ℕ) :
    Cp (After weak) (lazyT (νL K) (hostL weak K (.show h) s) T) (lazyT νR (idealHost weak K (.show h) (d, N)) U) := by
  simp only [hostL, idealHost]
  by_cases hh : h < K
  swap; · rw [dif_neg hh, if_neg hh]; exact cp_pure ⟨rfl, b⟩
  rw [dif_pos hh, if_pos hh, under_eq b.1.shares, length_eq b.1.shares]
  have mem : ∀ ℓ, ℓ ∈ (List.range d.shares.length).filter (d.Under h ·) ↔ d.Under h ℓ := fun ℓ => by
    simpa using under_lt
  have rest : ∀ (v : Dig) n1 (T' : Tab (VL K)), flat (mark s.1.names ⟨h, hh⟩ v) = n1 → (∀ e ∈ n1, e.1 ∈ h :: d.shown) →
      Tb weak T' U d.shares d.nonces n1 (N true) → Cp (After weak)
      (lazyT (νL K) ((showL K ((List.range d.shares.length).filter (d.Under h ·)) s.1.hedges s.2).bind fun u =>
        .ret ((v, fun ℓ => if d.Under h ℓ then nameOf u.1 ℓ else 0),
          ⟨{ s.1.desk with shown := h :: s.1.desk.shown }, mark s.1.names ⟨h, hh⟩ v, u.1⟩, u.2)) T')
      (lazyT νR (namedAll ((List.range d.shares.length).filter (d.Under h ·)) (N true) >>= fun l =>
        .ret ((v, fun ℓ => if d.Under h ℓ then nameOf l ℓ else 0), { d with shown := h :: d.shown },
          fun b => if b then l else n1)) U) := fun v n1 T' e1 e2 t => by
    refine (lazyT_bind ..).symm ▸ (lazyT_bind ..).symm ▸ cp_bind (cp_showAll _
      (fun ℓ k => (under_lt ((mem ℓ).1 k)).trans_le b.1.le) b.1.names2 b.1.hedges t) fun x y c => cp_pure ⟨?_,
        ⟨b.1.shares, b.1.le, b.1.nonces, congrArg (List.cons _) b.1.shown, e1, c.1, c.2.1, fun ℓ h' sh u => c.2.2.2.1 ℓ ?_, e2,
          fun z hz => ?_⟩, c.2.2.1⟩
    · refine congrArg (v, ·) (funext fun ℓ => ?_)
      split
      · exact nameOf_eq c.2.1 (c.2.2.2.1 ℓ (.inr ((mem ℓ).2 ‹_›)))
      · rfl
    · rcases List.mem_cons.1 sh with rfl | sh
      · exact .inr ((mem ℓ).2 u)
      · exact .inl (b.1.runs ℓ h' sh u)
    · rcases c.2.2.2.2 z hz with k | k
      · exact (b.1.named2 z k).imp fun h' u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩
      · exact ⟨h, List.mem_cons_self, (mem _).1 k⟩
  refine cp_named (ν₁ := νL K) (c := .inl (.name1 h)) rfl (PMF.map_id (unif Dig))
    ((Option.map_id_apply ..).trans (b.2.name1 h)) (fun v hv => ?_) fun v hv => ?_
  · exact rest v _ T ((flat_old (h := ⟨h, hh⟩) (b.1.names1 ▸ hv) v).trans b.1.names1)
      (fun e he => List.mem_cons_of_mem _ (b.1.named1 e he)) b.2
  · refine rest v _ _ ((flat_new (h := ⟨h, hh⟩) (b.1.names1 ▸ hv) v).trans (by rw [b.1.names1]; rfl)) (fun e he => ?_)
      (b.2.atName1 hv v)
    rcases List.mem_append.1 he with he | he
    · exact List.mem_cons_of_mem _ (b.1.named1 e he)
    · rw [List.mem_singleton.1 he]; exact List.mem_cons_self
end Refine.Nilas.Seeded.End

namespace Refine.Nilas.Seeded
open Common Common.Hop End
theorem endLe : EndLe := fun weak K B => by
  rw [chance_left]
  refine chance_le _ _ (Both weak) (fun F F' u => ?_) (fun x s t F F' r u => ?_) (fun a s t _ => le_rfl) B
  · show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
    rw [avg_pure, avg_pure]
    refine u _ _ _ ⟨⟨rfl, Nat.zero_le _, rfl, rfl, rfl, rfl, nofun, nofun, nofun, nofun⟩, fun z => ?_, fun _ _ => rfl,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    rcases z with ⟨_ | _, z⟩ <;> exact ite_self _
  · obtain ⟨s, T⟩ := s; obtain ⟨⟨d, N⟩, U⟩ := t
    have c : Cp (After weak) (lazyT (νL K) (hostL weak K x s) T) (lazyT νR (idealHost weak K x (d, N)) U) := by
      cases x
      exacts [step_ask r _, step_share r _ _, step_nonce r _ _, step_show r _]
    replace c := nest_eq weak K x s ▸ c
    refine ((congrArg (avg · F) (law_on ..)).trans_le (cp_map (R := fun a b => a.1 = b.1 ∧ Both weak a.2 b.2) c F F'
      fun a b e => ?_)).trans_eq (congrArg (avg · F') (law_on ..)).symm
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; obtain ⟨rfl, e⟩ := e; exact u _ _ _ e
end Refine.Nilas.Seeded
