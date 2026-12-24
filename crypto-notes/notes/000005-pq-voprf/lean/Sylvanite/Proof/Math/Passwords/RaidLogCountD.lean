import Sylvanite.Proof.Math.Passwords.RaidLogCountC
/-! The steps of the raid keep the invariant. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Count
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden Harden.Stray
variable [Channel]

variable {pre : Bytes → Bytes} {π : Par} {shape : Bytes → Option Shape} {rates : Rate × Rate}

theorem J.upd {s v} (h : J pre s v) {s' : Raid.Site ℕ Raid.St' ℕ}
    (a₁ : ∀ k ∈ s'.secrets, k ∈ s.secrets ∨ Has v.1 k.2 k.1 := by exact fun _ => .inl)
    (a₂ : ∀ k ∈ s'.keys, k ∈ s.keys ∨ v.1.held[k.2]? = some (some k.1) := by exact fun _ => .inl)
    (a₃ : s.asked ⊆ s'.asked := by exact List.Subset.refl _)
    (a₄ : ∀ m ∈ s'.mine, m ∈ s.mine ∨ v.1.started pre m.1 m.2.1 (pre m.2.2) := by exact fun _ => .inl)
    (a₅ : s.exposed ⊆ s'.exposed := by exact List.Subset.refl _)
    (a₆ : s.corrupt ⊆ s'.corrupt := by exact List.Subset.refl _)
    (a₇ : ∀ o ∈ s'.opened, o ∈ s.opened ∨ o.handle.length = 32 := by exact fun _ => .inl)
    (a₈ : ∀ j, some j ∈ s'.jobs → some j ∈ s.jobs ∨ JobOk s' v.1.held j := by exact fun _ => .inl)
    (a₉ : ∀ m ∈ s'.made, m ∈ s.made ∨ some m.kref ∈ v.1.held := by exact fun _ => .inl) :
    J pre s' v :=
  ⟨fun k m => (a₁ k m).elim (h.1 k) id, fun k m => (a₂ k m).elim (h.2 k) id,
    fun a m => (h.3 a m).imp fun _ e => ⟨e.1, a₃ e.2⟩, fun k m => (a₄ k m).elim (h.4 k) id,
    fun a m => (h.5 a m).imp fun _ e => ⟨e.1, a₅ e.2⟩, fun a m => (h.6 a m).imp fun _ e => ⟨a₆ e.1, e.2⟩,
    fun k m => (a₇ k m).elim (h.7 k) id, fun j m => (a₈ j m).elim (fun m => (h.8 j m).mono (List.Subset.refl _) a₅) id,
    fun k m => (a₉ k m).elim (h.9 k) id⟩

/-- What only grows in the game's state. -/
structure Grows (s s' : Raid.Site ℕ Raid.St' ℕ) : Prop where
  corrupt : s.corrupt ⊆ s'.corrupt
  pw : s.pw.isSome → s'.pw = s.pw
  exposed : s.exposed ⊆ s'.exposed
  lost : s.lost → s'.lost
  tried : s.tried ≤ s'.tried

theorem Grows.rfl' {s} : Grows s s := ⟨List.Subset.refl _, fun _ => rfl, List.Subset.refl _, id, le_rfl⟩

variable (pre) in
def Post (s : Raid.Site ℕ Raid.St' ℕ) (v : St₃) (s' : Raid.Site ℕ Raid.St' ℕ) (t : St₃) : Prop :=
  JG pre s' v t ∧ Grows s s'

theorem begin_j {s v} (h : J pre s v) (c : Cfg) {first}
    (hf : ∀ w, (∀ k ∈ w.key :: w.older, k ∈ s.keys) → Tri (Step pre π) (first w) v
      (fun o t => JG pre s v t ∧ Made' pre o.1 o.2.1 t) (JG pre s v)) :
    Along (Step pre π) (fun o t => Post pre s v o.2 t) (s.begin c first) v := by
  have k₀ : JG pre s v v := ⟨h, .rfl' _⟩
  refine (Tri.step (p := fun w => ∀ k ∈ w.key :: w.older, k ∈ s.keys) ?_ hf).run.bind ?_
  · refine (Tri.check _ fun _ => k₀).step fun _ ok => (Tri.need _ fun _ => k₀).step fun key ek =>
      .pure' ⟨fun k m => ?_, rfl⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_of_getElem? ek
    · obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m; exact List.mem_of_getElem? e
  rintro (_ | ⟨m, p, kind⟩) t x
  · exact ⟨⟨x.1.upd (a₈ := fun j m => .inl (by simpa using m)), x.2⟩,
      List.Subset.refl _, fun _ => rfl, List.Subset.refl _, id, le_rfl⟩
  obtain ⟨x, md⟩ := x
  have ex : ∀ {b : Bool} {x}, s.exposed ⊆ if b then x :: s.exposed else s.exposed := by
    intro b x; split_ifs; exacts [List.subset_cons_self .., List.Subset.refl _]
  refine ⟨⟨x.1.upd (a₄ := fun a e => (List.mem_append.1 e).symm.imp id fun e => ?_)
    (a₅ := ex) (a₈ := fun j e => (List.mem_append.1 e).imp id fun e => ?_), x.2⟩,
    List.Subset.refl _, fun _ => rfl, ex, id, le_rfl⟩
  · obtain ⟨q, e', rfl⟩ := List.mem_map.1 e; exact md.2.2 q e'
  · cases List.mem_singleton.1 e
    refine ⟨md.1, md.2.1, ?_⟩
    rintro _ _ rfl; exact .head _

theorem finish_j {s v₀ v} (h : JG pre s v₀ v) {j : Job Raid.St'} (hh : some j.p.record.kref ∈ v.1.held)
    (hl : j.p.record.handle.length = 32) (resp) (rogue : Bool) :
    Along (Step pre π) (fun o t => JG pre o.2 v₀ t ∧ Grows s o.2 ∧ ∀ r st, j.kind = .named (some r) st → rogue → o.2.lost)
      (s.finish j resp rogue) v := by
  have z : loud.fin * j.p.states.length + loud.block * 2 + loud.hard = 0 := by simp [loud]
  have rw₀ : SpP loud (fun _ => True) (j.p.rw resp : Party ℕ Raid.St' ℕ _) 0 :=
    ((SpP.agree _ le_rfl).mono (fun _ e => e) (by simp [loud])).zb fun _ _ =>
      (SpP.rw ..).mono (fun _ _ => trivial) (by simp [loud])
  have ve := fun st => (quiet_tri (π := π) (c := verified j.p st resp) (P := fun o => o.handle.length = 32)
    (rw₀.zb fun _ _ => ((SpP.disclose ..).mono (fun _ _ => trivial) (by simp [loud])).zb fun _ _ => .pure' hl)
    (s := s) (v₀ := v) ⟨h.1, .rfl' _⟩).run
  have op : ∀ {r : Except Err Opened} {P : Prop}, (match r with | .ok a => a.handle.length = 32 ∧ P | .error _ => P) →
      P ∧ ∀ o ∈ s.opened ++ r.toOption.toList, o ∈ s.opened ∨ o.handle.length = 32 := by
    rintro (_ | r) P e
    · exact ⟨e, by simp +contextual [Except.toOption]⟩
    · exact ⟨e.2, fun o m => (List.mem_append.1 m).imp id fun m => by cases List.mem_singleton.1 m; exact e.1⟩
  unfold Site.finish
  split
  · rename_i sec e
    refine (quiet_tri (π := π) (c := enrolled j.p sec resp) (P := fun _ => True) (rw₀.zb fun _ _ =>
      ((SpP.enclose sec.length (by omega)).mono (fun _ _ => trivial) (by simp [loud])).zb fun _ _ =>
        (SpP.lift _).mono fun _ _ => trivial) (s := s) (v₀ := v) ⟨h.1, .rfl' _⟩).run.map fun r t x => ?_
    have x : JG pre s v t := by cases r; exacts [x, x.2]
    refine ⟨⟨x.1.upd (a₉ := fun m e => (List.mem_append.1 e).imp id fun e => ?_), h.2.trans x.2⟩,
      ⟨List.Subset.refl _, fun _ => rfl, List.Subset.refl _, id, le_rfl⟩, by simp [e]⟩
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 e
    exact x.2.held.subset hh
  · exact (ve _).map fun r t x => have y := op (r := r) (P := JG pre s v t) (by cases r <;> exact x)
      ⟨⟨y.1.1.upd (a₇ := y.2), h.2.trans y.1.2⟩,
      ⟨List.Subset.refl _, fun _ => rfl, List.Subset.refl _, fun e => by simp [e], le_rfl⟩, fun _ _ k e => by
        rename_i k' _ _; cases k'.symm.trans k; simp [e]⟩
  · rename_i e
    exact (ve _).map fun r t x => have y := op (r := r) (P := JG pre s v t) (by cases r <;> exact x)
      ⟨⟨y.1.1.upd (a₇ := y.2), h.2.trans y.1.2⟩,
      ⟨List.Subset.refl _, fun _ => rfl, List.Subset.refl _, id, Nat.le_add_right ..⟩, by simp [e]⟩

/-- The state with what the call will expose or lose. -/
def ahead (shape : Bytes → Option Shape) : Op → Raid.Site ℕ Raid.St' ℕ → Raid.Site ℕ Raid.St' ℕ
  | .steal i, s => s.made[i]?.elim s fun m =>
    { s with exposed := (m.kref, m.tag) :: s.exposed, lost := s.lost || m.rogue }
  | .reply j _, s => match s.jobs[j]?.join with
    | some ⟨_, _, p, .named (some _) _⟩ => { s with lost := s.lost || s.bends shape p.record.kref }
    | _ => s
  | _, s => s

theorem close_j {s v} (h : J pre s v) (j) : J pre (s.close j) v :=
  h.upd (a₈ := fun _ m => .inl ((List.mem_or_eq_of_mem_set m).resolve_right (by simp)))

theorem step_j {s v} (b q) (h : J pre (ahead shape q s) v) :
    Along (Step pre π) (fun o t => Post pre (ahead shape q s) v o.2 t) (Site.step shape rates b q s) v := by
  have r₀ : ∀ {s}, J pre s v → Post pre s v s v := fun h => ⟨⟨h, .rfl' _⟩, .rfl'⟩
  have mp : ∀ {β s} {c : Party ℕ Raid.St' ℕ (Bytes × Waiting Raid.St' × β)} {f : β → Kind} {u},
      Tri (Step pre π) c u (fun o t => JG pre s v t ∧ Made' pre o.1 o.2.1 t) (JG pre s v) →
      Tri (Step pre π) (Prod.map id (Prod.map id f) <$> c) u
        (fun o t => JG pre s v t ∧ Made' pre o.1 o.2.1 t) (JG pre s v) :=
    fun x => x.map fun _ _ e => e
  have G : ∀ {s s' : Raid.Site ℕ Raid.St' ℕ}, s'.corrupt = s.corrupt → s'.pw = s.pw → s'.exposed = s.exposed →
      s'.lost = s.lost → s'.tried = s.tried → Grows s s' := fun a b c d e =>
    ⟨a ▸ List.Subset.refl _, fun _ => b, c ▸ List.Subset.refl _, d ▸ id, e.ge⟩
  cases q <;> simp only [Site.step]
  case key =>
    rintro (_ | ⟨sk, pk, kref⟩) t x
    · exact ⟨⟨h.quiet x rfl, x.gen⟩, .rfl'⟩
    intro k u y
    refine ⟨⟨((h.quiet x rfl).quiet y rfl).upd (a₁ := fun k m => (List.mem_append.1 m).imp id fun m => ?_)
      (a₂ := fun k m => (List.mem_append.1 m).imp id fun m => ?_), x.gen.trans y.gen⟩, G rfl rfl rfl rfl rfl⟩
    · cases List.mem_singleton.1 m; exact y.gen.has (x.out _ rfl)
    · obtain ⟨_, m, rfl⟩ := List.mem_map.1 m; exact y.out _ (by simpa using m)
  case load =>
    refine fun k u y => ⟨⟨(h.quiet y rfl).upd (a₂ := fun k m => (List.mem_append.1 m).imp id fun m => ?_), y.gen⟩,
      G rfl rfl rfl rfl rfl⟩
    obtain ⟨_, m, rfl⟩ := List.mem_map.1 m; exact y.out _ (by simpa using m)
  case corrupt i =>
    cases e : s.secrets[i]? with
    | none => exact r₀ h
    | some k =>
      refine fun _ t x => ⟨⟨h.step x (List.Subset.refl _) (List.subset_cons_self ..) (fun _ e => e.elim) ?_, x.gen⟩,
        List.subset_cons_self .., fun _ => rfl, List.Subset.refl _, id, le_rfl⟩
      rintro _ rfl
      exact ⟨_, .head _, h.secrets k (List.mem_of_getElem? e)⟩
  case draw =>
    split_ifs with e
    · exact r₀ h
    · exact fun _ _ => ⟨⟨h.upd, .rfl' _⟩, List.Subset.refl _, fun x => (e x).elim, List.Subset.refl _, id, le_rfl⟩
  case send =>
    exact (send_j ⟨h, .rfl' _⟩ ..).mono fun o t ⟨a, _, _, _, _, e⟩ => ⟨a, e ▸ G rfl rfl rfl rfl rfl⟩
  case enrol =>
    have k₀ : JG pre s v v := ⟨h, .rfl' _⟩
    exact begin_j h _ fun w hw => (Tri.check _ fun _ => k₀).step fun _ _ =>
      (Tri.need _ fun _ => k₀).step fun _ _ => mp (enrol_j k₀ hw ..)
  case verify =>
    have k₀ : JG pre s v v := ⟨h, .rfl' _⟩
    exact begin_j h _ fun w hw =>
      (Tri.need _ fun _ => k₀).step fun _ _ => mp (verify_j k₀ hw ..)
  case rekey =>
    have k₀ : JG pre s v v := ⟨h, .rfl' _⟩
    exact begin_j h _ fun w hw => (Tri.need _ fun _ => k₀).step fun o eo =>
      mp (rekey_j k₀ hw (h.opened o (List.mem_of_getElem? eo)))
  case again c i g =>
    cases s.made[i]? with
    | none => exact r₀ h
    | some m =>
      have k₀ : JG pre s v v := ⟨h, .rfl' _⟩
      exact begin_j h _ fun w hw => (Tri.need _ fun _ => k₀).step fun _ _ => mp (verify_j k₀ hw ..)
  case deliver j n =>
    cases e : s.jobs[j]?.join with
    | none => exact r₀ h
    | some job =>
      have ok := h.jobs job (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      refine Along.bind (send_j ⟨h, .rfl' _⟩ ..) ?_
      rintro ⟨_ | resp, _⟩ t ⟨a, _, _, _, _, rfl⟩
      · exact ⟨a, G rfl rfl rfl rfl rfl⟩
      · exact (finish_j ⟨close_j a.1 j, a.2⟩ (a.2.held.subset ok.held) ok.handle ..).map fun _ _ x =>
          ⟨x.1, x.2.1.1, x.2.1.2, x.2.1.3, x.2.1.4, x.2.1.5⟩
  case reply j resp =>
    simp only [ahead] at h ⊢
    cases e : s.jobs[j]?.join with
    | none => rw [e] at h; exact r₀ h
    | some job =>
      rw [e] at h
      have h₀ : J pre s v := by split at h; exacts [h.upd, h]
      have ok := h₀.jobs job (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      simp only [Option.elim]
      split_ifs with hd
      · refine (finish_j ⟨close_j h₀ j, .rfl' _⟩ ok.held ok.handle ..).map fun _ _ x => ⟨⟨x.1.1.upd, x.1.2⟩, ?_⟩
        split
        · rename_i d; cases d
          exact ⟨x.2.1.1, x.2.1.2, x.2.1.3, fun c => (Bool.or_eq_true_iff.1 c).elim x.2.1.4 (x.2.2 _ _ rfl), x.2.1.5⟩
        · exact ⟨x.2.1.1, x.2.1.2, x.2.1.3, x.2.1.4, x.2.1.5⟩
      · refine ⟨⟨h₀, .rfl' _⟩, ?_⟩
        split
        · rename_i d; cases d
          exact G rfl rfl rfl (by simp [Site.bends, (not_or.1 hd).1]) rfl
        · exact .rfl'
  case steal i =>
    simp only [ahead] at h ⊢
    cases e : s.made[i]? with
    | none => rw [e] at h; exact r₀ h
    | some m => rw [e] at h; exact ⟨⟨h.upd, .rfl' _⟩, G rfl rfl rfl rfl rfl⟩

/-- The reads under a set of corrupt keys are at most the largest of their counters. -/
def Bnd (s : Raid.Site ℕ Raid.St' ℕ) (g : Uc.Fn) (Off : List Triple) : Prop := ∀ (P : ℕ → Bool) (m : ℕ),
  (∀ c ∈ s.corrupt, ∀ i, P i → Has g i c.1 → c.2 ≤ m) → Off.countP (P ·.1) ≤ m

variable (π) in
/-- The game has left the budget for a reason that is not a count. -/
def Bad (s : Raid.Site ℕ Raid.St' ℕ) (g : Uc.Fn) : Prop := (∃ d ∈ s.pw, ¬ Dict π.g' π.p d.1) ∨ s.lost ∨
  ∃ e ∈ s.exposed, some e.1 ∈ g.held ∧ some e.1 ∉ g.keys

variable (pre π) in
def Inv (s : Raid.Site ℕ Raid.St' ℕ) (v : St₃) : Prop := J pre s v ∧ v.2.1.tried.length ≤ s.tried ∧
  ∃ Off, Core pre π (Bad π s v.1) Off v ∧ (π.offline → Bnd s v.1 Off)

theorem le_foldr_max {l : List ℕ∞} {a} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction h with
  | head => exact le_max_left ..
  | tail _ _ ih => exact ih.trans (le_max_right ..)

theorem countP_le_sum (B : List Triple) (U : List (ℕ × Bytes)) :
    B.countP (fun p => (p.1, p.2.1) ∈ U) ≤ ∑ x ∈ U.toFinset, bought B x.1 x.2 := by
  induction B with
  | nil => simp
  | cons p B ih =>
    simp only [bought, List.countP_cons, Finset.sum_add_distrib, decide_eq_true_eq, Prod.mk.eta,
      Finset.sum_ite_eq, List.mem_toFinset] at ih ⊢
    omega

theorem Inv.fine {s v} (h : Inv pre π s v) (w : s.Within π) : ¬ v.2.1.spent := fun sp => by
  obtain ⟨j, tr, Off, ⟨-, wh, B, pd, ts⟩, bd⟩ := h
  set mx := ((s.corrupt.filter fun c => ∃ e ∈ s.exposed, e.1 = c.1).map fun c =>
    if π.offline then (c.2 : ℕ∞) else ⊤).foldr max 0 with hm
  have w₁ := w.1
  have nl : ¬ (s.lost ∨ ∃ e ∈ s.exposed, e.1 ∉ s.secrets.map Prod.fst) := fun e => by
    rw [Site.guesses, if_pos e] at w₁; exact absurd w₁ (by simp)
  have wg : (s.online : ℕ∞) + s.tried + mx ≤ π.g := by simpa only [Site.guesses, if_neg nl] using w₁
  have big : ∀ u ∈ v.2.1.used, ∀ c ∈ s.corrupt, Has v.1 u.1 c.1 → (if π.offline then (c.2 : ℕ∞) else ⊤) ≤ mx :=
    fun u mu c mc hc => by
      obtain ⟨r, a, b⟩ := j.used u mu
      cases a.symm.trans hc
      exact le_foldr_max (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨mc, by simpa using ⟨_, b⟩⟩, rfl⟩)
  have fin : mx ≠ ⊤ := fun e => by simp [e] at wg
  have nc : π.offline = false → ∀ u ∈ v.2.1.used, u.1 ∉ v.1.corrupt := fun o u mu x => by
    obtain ⟨c, mc, hc⟩ := j.cor _ x
    exact fin (top_le_iff.1 (by simpa [o] using big u mu c mc hc))
  rcases wh sp with (⟨d, md, x⟩ | x | ⟨e, me, -, x⟩) | lt | ⟨o, u, mu, x⟩
  · exact x (w.2 d md)
  · exact nl (.inl x)
  · refine nl (.inr ⟨e, me, fun m => x ?_⟩)
    obtain ⟨k, mk, ek⟩ := List.mem_map.1 m
    exact ek ▸ List.mem_of_getElem? (j.secrets k mk)
  swap; · exact nc o u mu x
  lift mx to ℕ using fin with k
  have on : ∑ x ∈ v.2.1.used.toFinset, bought B x.1 x.2 ≤ s.online := by
    have := pd.sum_le (log := s.asked) (mine := s.mine) v.2.1.used.toFinset (fun a => (a.1, a.2.1) ∈ s.exposed)
      (fun a m => by obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m; exact j.log a ma) j.mine fun x m r e _ => by
        obtain ⟨r', a, b⟩ := j.used x (List.mem_toFinset.1 m)
        cases a.symm.trans e; exact b
    simpa [Site.online] using this
  let Off' := if π.offline then Off else []
  have off : Off'.countP (fun p => ∃ u ∈ v.2.1.used, u.1 = p.1) ≤ k := by
    cases o : π.offline
    · simp [Off', o]
    · simp only [Off', o, if_true]
      refine bd o (fun i => ∃ u ∈ v.2.1.used, u.1 = i) k fun c mc i hi hc => ?_
      obtain ⟨u, mu, rfl⟩ := of_decide_eq_true hi
      simpa [o] using big u mu c mc hc
  have cd : ((v.2.1.tested.filter fun t => (t.1, t.2.1) ∈ v.2.1.used).map (·.2.2)).toFinset.card ≤ B.countP (fun p => (p.1, p.2.1) ∈ v.2.1.used) +
      Off'.countP fun p => ∃ u ∈ v.2.1.used, u.1 = p.1 := by
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, ← List.length_append,
      ← List.length_map (f := (·.2.2))]
    refine le_trans (Finset.card_le_card fun x hx => ?_) (List.toFinset_card_le _)
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, List.mem_append] at hx ⊢
    obtain ⟨p, ⟨m, u⟩, e⟩ := hx
    refine ⟨p, (ts p m).imp (⟨·, u⟩) fun ⟨c, o⟩ => ⟨?_, _, u, rfl⟩, e⟩
    cases z : π.offline
    · exact (nc z _ u c).elim
    · simpa [Off', z] using o z
  have := countP_le_sum B v.2.1.used
  have : s.online + s.tried + k ≤ π.g := by exact_mod_cast wg
  have := (List.toFinset_card_le _).trans tr
  have : v.2.1.cand.card ≤ _ := Finset.card_union_le ..
  omega

end Sylvanite.Pw.Raid.Count
