import MoulinHelped.Adaptive.Proof.LiesVerdictInv
/-! # Each step of the box that refuses keeps the invariant -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar.Veil
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Call Trail Hosts honest back stage ideal Flat Good Sent Whole Marked Ok Fits sent_cons sent_open)
open scoped ENNReal
variable {G : Setup} {c x : Call G} {l : Trail G} {z : St G}

theorem Inv.opens (I : Inv l z) {no} (o : Ok l (.inl no)) (y : ℕ → Vals) : Inv ((.inl no, false) :: l) { z with b := { z.b with guards := y } } := by
  have old {x : Call G} {r} (h : (.inr x, r) ∈ (Sum.inl no, false) :: l) : (.inr x, r) ∈ l := (List.mem_cons.1 h).resolve_left nofun
  exact ⟨⟨o, I.good⟩, fun j d => (I.marked j d).trans sent_open.symm, fun x r h => I.kept x r (old h),
    fun x h w => I.noted x (old h) (Brief.whole_open.1 w), fun x h => I.sh x (old h), fun d j h => I.free d j fun s => h (s.cons _),
    fun d j s => I.pads d j (sent_open.1 s), fun d δ => ⟨(I.ns d δ).1, fun h => (I.ns d δ).2 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩, I.rare,
    fun p hp => let ⟨h1, h2, h3, x, r, hx, h⟩ := I.paid p hp; ⟨h1, h2, h3, x, r, List.mem_cons_of_mem _ hx, h⟩⟩
theorem Inv.quiet (I : Inv l z) (o : Ok l (.inr c)) (S : Same l (.inr c)) {ok : Noise G → Prop} {T : Finset (ℕ × ℕ × ℕ)}
    (rare : avg (unif (Noise G)) (fun δ => if ok δ then 0 else 1) ≤ #T * rateQ)
    (paid : ∀ p ∈ T, p ∈ z.T ∨ p.1 < G.maxRuns ∧ p.2.1 < 128 ∧ p.2.2 < 32 ∧ stage c.step = 3 ∧ c.no = p.1 ∧ place c = p.2.1 ∧ p.2.2 ∈ c.ts) :
    Inv ((.inr c, false) :: l) { z with t := Liar.learn z.t (.inr c), ok := ok, T := T } := by
  have old {x : Call G} (h : (.inr x, true) ∈ (Sum.inr c, false) :: l) : (.inr x, true) ∈ l := (List.mem_cons.1 h).resolve_left fun e => by cases e
  have back {j d} (s : Sent ((.inr c, false) :: l) j d) : Sent l j d := (sent_cons.1 s).resolve_left fun e => by cases e.1
  refine ⟨⟨o, I.good⟩, I.marked.quiet, I.kept' S, fun x h w => I.noted x (old h) fun j hj => back (w j hj), fun x h δ => ?_,
    fun d j h => I.free d j fun s => h (s.cons _), fun d j s => I.pads d j (back s),
    fun d δ => ⟨(I.ns d δ).1, fun h => (I.ns d δ).2 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩, rare, fun p hp => ?_⟩
  · exact (I.sh x (old h) δ).trans (I.hide o S (List.mem_cons_of_mem _ (old h))).symm
  · rcases paid p hp with h | ⟨h1, h2, h3, h⟩
    · obtain ⟨h1, h2, h3, x, r, hx, h⟩ := I.paid p h; exact ⟨h1, h2, h3, x, r, List.mem_cons_of_mem _ hx, h⟩
    · exact ⟨h1, h2, h3, c, false, List.mem_cons_self, h⟩
theorem Inv.refused (I : Inv l z) (o : Ok l (.inr c)) (S : Same l (.inr c)) (h : Tried z.t c) : Inv ((.inr c, false) :: l) (z.refused c) := by
  have g : Good ((.inr c, false) :: l) := ⟨o, I.good⟩
  have hd : c.ts.headD 0 ∈ c.ts := by
    obtain ⟨-, τ, hτ, -⟩ := h
    have := Brief.live_ts hτ
    rcases e : c.ts with _ | ⟨a, m⟩
    · rw [e] at this; cases this
    · exact List.mem_cons_self
  have new : (c.no, place c, c.ts.headD 0) ∉ z.T := fun m => by
    obtain ⟨-, -, -, x, r, hx, kx, nx, px, tx⟩ := I.paid _ m
    have B := o.2.2.1 x r hx
    have ty := (B.batch nx).1
    have seat : x.seat = c.seat := by
      have mx : x.seat ∈ c.dg.task.signers.sort (· ≤ ·) := (mem_sort _).2 (ty ▸ (mem_sdiff.1 (I.good.formed hx).seat.1).1)
      rw [place, place, ty] at px
      exact (List.idxOf_inj mx).1 px
    exact B.once nx seat (by have := h.1; omega) tx hd
  refine I.quiet o S ?_ fun p hp => (mem_insert.1 hp).symm.imp_right fun e => ?_
  · rw [card_insert_of_notMem new, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine le_trans (Up.mean_mono _ fun δ _ => ?_) ((Up.mean_add ..).trans_le (add_le_add I.rare (I.guess o h)))
    by_cases a : z.ok δ <;> by_cases b : c.holds ((z.lift δ).last c) <;> simp [a, b]
  · subst e
    exact ⟨g.lt List.mem_cons_self, (place_lt o.1).trans_le o.1.seat.2, o.1.ts.2 _ hd, h.1, rfl, rfl, hd⟩
theorem Inv.sent (I : Inv l z) (o : Ok l (.inr c)) (S : Same l (.inr c)) (u : Vals) : Inv ((.inr c, true) :: l) (z.sent c u) := by
  have g : Good ((.inr c, true) :: l) := ⟨o, I.good⟩
  have apart {x : Call G} (hx : (.inr x, true) ∈ l) : ¬ (x.dg = c.dg ∧ x.seat = c.seat) := fun e => o.fresh ⟨x, hx, e.2, e.1⟩
  refine ⟨g, I.marked.sends _ _, I.kept' S, fun x h w k => ?_, fun x h δ => ?_, fun d j h δ => ?_, fun d j s => ?_, fun d δ => ?_, I.rare,
    fun p hp => let ⟨h1, h2, h3, x, r, hx, h⟩ := I.paid p hp; ⟨h1, h2, h3, x, r, List.mem_cons_of_mem _ hx, h⟩⟩
  · by_cases e : x.dg = c.dg
    · have la : z.b.Last c := Brief.last_of_whole I.marked (e ▸ w)
      have st := (g.same h List.mem_cons_self e).2
      have zero : Brief.ideal c z.b u = 0 := by
        rw [st] at k
        unfold Brief.ideal
        rcases hs : c.step with _ | _ | _ | _ | _ | _ | _ <;> rw [hs] at k <;> first | rfl | cases k
      show (z.b.sends c u (Brief.ideal c z.b u)).2.notes x.dg = _
      rw [Brief.sends_notes la, e, update_self, zero, add_zero, ← I.kept' S x _ h, e]
      exact (update_self c.dg c.true' z.t).symm
    · have w' := Brief.whole_of_ne w fun _ => Ne.symm e
      exact (Brief.Hid.sends_notes o _ _ _ w').trans (I.noted x ((List.mem_cons.1 h).resolve_left fun q => by cases q; exact e rfl) w' k)
  · refine Eq.trans ?_ (I.hide o S h).symm
    show update (z.sh δ) c.dg (update (z.sh δ c.dg) c.seat (Veil.hide c z.t δ)) x.dg x.seat = _
    rcases List.mem_cons.1 h with q | hx
    · cases q; rw [update_self, update_self]
    by_cases e : x.dg = c.dg
    · rw [e, update_self, update_of_ne fun q => apart hx ⟨e, q⟩, ← e, I.sh x hx]
    · rw [update_of_ne e, I.sh x hx]
  · show update (z.sh δ) c.dg (update (z.sh δ c.dg) c.seat (Veil.hide c z.t δ)) d j = _
    have old := I.free d j (fun s => h (s.cons _)) δ
    by_cases e : d = c.dg
    · subst e
      rw [update_self, update_of_ne fun q => h (sent_cons.2 (.inl ⟨rfl, q.symm, rfl⟩)), old]
    · rw [update_of_ne e, old]
  · exact Brief.Hid.sends_pads _ _ ((sent_cons.1 s).imp (·.2.2.symm) (I.pads d j))
  · show (∀ k, ((if z.b.Last c then update (z.ns δ) c.dg (spread (z.sh δ) c (Veil.hide c z.t δ)) else z.ns δ) d k).1 = 0) ∧
      (_ → (if z.b.Last c then update (z.ns δ) c.dg (spread (z.sh δ) c (Veil.hide c z.t δ)) else z.ns δ) d = 0)
    have old : (∀ k, (z.ns δ d k).1 = 0) ∧ ((∀ x : Call G, (.inr x, true) ∈ (Sum.inr c, true) :: l → x.dg = d → stage x.step ≠ 2) → z.ns δ d = 0) :=
      ⟨(I.ns d δ).1, fun h => (I.ns d δ).2 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    split_ifs
    swap
    · exact old
    by_cases e : d = c.dg
    swap
    · rw [update_of_ne e]; exact old
    subst e
    rw [update_self]
    have each (p : Vals → Prop) (add : ∀ a b, p a → p b → p (a + b)) (zero : p 0)
        (h : ∀ x : Call G, (.inr x, true) ∈ (Sum.inr c, true) :: l → x.dg = c.dg → p (Veil.hide x z.t δ)) :
        p (spread (z.sh δ) c (Veil.hide c z.t δ)) := add _ _ (h c List.mem_cons_self rfl) (sum_induction _ p add zero fun j _ => by
      by_cases s : Sent l j c.dg
      · obtain ⟨x, hx, rfl, e⟩ := s
        rw [← e, I.sh x hx]; exact h x (List.mem_cons_of_mem _ hx) e
      · rw [I.free _ _ s]; exact zero)
    exact ⟨each (fun v => ∀ k, (v k).1 = 0) (fun a b ha hb k => by rw [Pi.add_apply, Prod.fst_add, ha, hb, add_zero]) (fun _ => rfl)
        fun x _ _ => hide_fst δ,
      fun h => each (· = 0) (fun a b ha hb => by rw [ha, hb, add_zero]) rfl fun x hx e => if_neg (h x hx e)⟩
theorem keeps (l : Trail G) (z : St G) (x : Brief.Ask G) (I : Inv l z) (R : Rule l x) :
    ∀ r ∈ (strict x z).support, Fits x r.1 ∧ Inv ((x, r.1.isSome) :: l) r.2 := by
  intro r hr
  rcases x with no | c
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨rfl, I.opens R.1 _⟩
  simp only [strict] at hr
  split_ifs at hr with h h'
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨fun k => by have := h.1; omega, I.refused R.1 R.2 h⟩
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun _ => rfl, I.sent R.1 R.2 _⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨fun k => absurd (Brief.Hid.holds_low R.1 k _) h', I.quiet R.1 R.2 I.rare fun _ => .inl⟩
end MoulinHelped.Adaptive.Liar.Veil
