-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.LinkPlaceOwed`.
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPlacePad
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Place
open Moulin.Engine (nth)
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {x : Vault G} {s s₀ : HiddenStore G} {l : Link G} {j : Party G} {h : Bool} {y : Bytes}
  {S : Place → Place → Prop} {Fl : Finset (Party G)} {K : List (SessionId G)} {O : Place → Ent G → Prop} {U D : Place → Prop}

def lateAt (l : Link G) (y : Bytes) (j : Party G) (h : Bool) : Low G Drawn :=
  safely (.onlinePad (l.keys j) [y, l.task.part (min l.party j), l.task.part (max l.party j)] h)
theorem signed_two (y : Bytes) (j : Party G) : l.signed y j = lateAt l y j false >>= fun v => lateAt l y j true >>= fun w => pure (piece l j v w) := by
  unfold MoulinHelped.Adaptive.OnBytes.Link.signed
  simp only [lateAt, seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
theorem piece_plus (v w u u' : Drawn) : piece l j (plus false v u) (plus true w u') - piece l j u u' = piece l j v w := by
  funext n
  have a : (((nth (plus false v u) n : ℕ) : Fp), ((nth (plus true w u') n : ℕ) : Fq)) =
      ((((nth v n : ℕ) : Fp), ((nth w n : ℕ) : Fq)) : Twin) + (((nth u n : ℕ) : Fp), ((nth u' n : ℕ) : Fq)) := by
    unfold nth; split_ifs
    · exact Prod.ext ((ZMod.natCast_mod _ _).trans (Nat.cast_add ..)) ((ZMod.natCast_mod _ _).trans (Nat.cast_add ..))
    · simp
  simp only [piece, Pi.sub_apply, a, mul_add, add_sub_cancel_right]
theorem sim_late (po : Open s l j) (gr : Grow s s₀) : Sim k g x (lateAt l y j h) (lateAt l y j h) (PMid S Fl K O U D s₀)
    fun v v' t => v = v' ∧ PMid S Fl K O U D s₀ t := Sim.of fun t ⟨c, gt⟩ => by
  obtain ⟨e, po, op⟩ := po
  exact (sim_open c (by rw [(gr.trans gt).1]; exact po) (by rw [(gr.trans gt).1]; exact op)).mono (fun _ q => q) fun _ _ _ q => ⟨q.1, q.2 ▸ ⟨c, gt⟩⟩
theorem sim_signed (po : Open s l j) (gr : Grow s s₀) : Sim k g x (l.signed y j) (l.signed y j) (PMid S Fl K O U D s₀)
    fun v v' t => v = v' ∧ PMid S Fl K O U D s₀ t := by
  rw [signed_two]
  exact (sim_late po gr).bind fun v v' => Sim.of fun t ⟨e, p⟩ => ((sim_late po gr).mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind
    fun w w' => Sim.pure fun t₂ ⟨e', p'⟩ => ⟨by rw [e, e'], p'⟩
theorem sim_shift {c u} (po : pairOf s l j = some (.inl c)) (gr : Grow s s₀) (o : S (cpt s l j h l.ctx) (cpt s l j h l.sid))
    (one : ∀ q, S (cpt s l j h l.ctx) q → q = cpt s l j h l.sid) (hq : Has s (cpt s l j h l.sid) h u) :
    Sim k g x (lateAt l l.ctx j h) (lateAt l l.ctx j h) (PMid S Fl K O U D s₀) fun v w t => v = plus h w u ∧ PMid S Fl K O U D s₀ t :=
  Sim.of fun t ⟨co, gt⟩ => .atom fun t' q F F' hF => by
    subst q
    have ps : t'.1.pairs = s.pairs := by rw [(gr.trans gt).1]
    have ps' : t'.2.1.pairs = s.pairs := by rw [co.same, ps]
    have := draws_shift (g := g) co o one (hq.grow (gr.trans gt)) F F' fun w t₁ c₁ g₁ => hF _ w t₁ ⟨rfl, c₁, gt.trans g₁⟩
    simp only [cpt, po, Option.bind_some, Sum.getLeft?_inl, Option.getD_some] at this
    simp only [Linking.plain, HiddenStore.answer, ps, ps', getD_of po, Sum.elim_inl]
    exact this
theorem sim_stated {c u} (po : pairOf s l j = some (.inl c)) (gr : Grow s s₀) (hq : Has s (cpt s l j h y) h u) :
    Sim k g x (lateAt l y j h) (pure ()) (PMid S Fl K O U D s₀) fun v _ t => v = u ∧ PMid S Fl K O U D s₀ t :=
  Sim.of fun t ⟨co, gt⟩ => Sim.unsample (.lone fun t' q F F' hF => by
    subst q
    have ps : t'.1.pairs = s.pairs := by rw [(gr.trans gt).1]
    have := (hq.grow (gr.trans gt)).1
    simp only [cpt, po, Option.bind_some, Sum.getLeft?_inl, Option.getD_some] at this
    simp only [Linking.plain, HiddenStore.answer, ps, getD_of po, Sum.elim_inl, HiddenStore.draws, this, fixed_pure, avg_pure]
    exact hF u () t' ⟨rfl, co, gt⟩)
def repOne (ideal : Bool) (l : Link G) (j : Party G) : Low G Vals := do
  let x ← l.signed l.ctx j
  (x - ·) <$> if ¬ ideal ∨ j ∈ l.fallen then l.signed l.sid j else pure 0
theorem sim_rep (hj : j ∈ l.fallen ∧ Open s l j ∨ j ∉ l.fallen ∧ (∃ c, pairOf s l j = some (.inl c)) ∧ ∀ h,
      S (cpt s l j h l.ctx) (cpt s l j h l.sid) ∧ (∀ q, S (cpt s l j h l.ctx) q → q = cpt s l j h l.sid) ∧ ∃ u, Has s (cpt s l j h l.sid) h u) :
    Sim k g x (repOne false l j) (repOne true l j) (PMid S Fl K O U D s) fun v v' t => v = v' ∧ PMid S Fl K O U D s t := by
  have gr := Grow.refl s
  rcases hj with ⟨c, po⟩ | ⟨c, ⟨b, po⟩, sh⟩
  · simp only [repOne, c, or_true, if_true]
    exact (sim_signed po gr).bind fun v v' => Sim.of fun t ⟨e, p⟩ => Sim.map (((sim_signed po gr).mono (fun t' (q : t' = t) => q ▸ p)
      fun _ _ _ h => ⟨by rw [e, h.1], h.2⟩))
  obtain ⟨a1, a2, u, a3⟩ := sh false; obtain ⟨b1, b2, u', b3⟩ := sh true
  simp only [repOne, c, or_false, Bool.false_eq_true, not_false_eq_true, if_true, not_true, if_false, signed_two, map_eq_pure_bind,
    LawfulMonad.bind_assoc, LawfulMonad.pure_bind, sub_zero]
  refine (sim_shift po gr a1 a2 a3).bind fun v w => Sim.of fun t ⟨e, p⟩ =>
    ((sim_shift po gr b1 b2 b3).mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind fun v' w' => Sim.of fun t₂ ⟨e', p'⟩ =>
    ((sim_stated po gr a3).mono (fun t' (q : t' = t₂) => q ▸ p') fun _ _ _ h => h).left fun z => Sim.of fun t₃ ⟨f, p₃⟩ =>
    ((sim_stated po gr b3).mono (fun t' (q : t' = t₃) => q ▸ p₃) fun _ _ _ h => h).left fun z' => Sim.pure fun t₄ ⟨f', p₄⟩ => ⟨?_, p₄⟩
  rw [e, e', f, f', piece_plus]
theorem seal_more {S' : Place → Place → Prop} {U' : Place → Prop} {t : Tri G} (c : Core S Fl K O U D t) (up : ∀ p q, S p q → S' p q) (u : ∀ x, U x → U' x)
    (new : ∀ p q, S' p q → S p q ∨ (p.1 = 1 ∧ p.2.2.1 = label "pad" ∧ ¬ Place.Shown t.1 p ∧ ∀ e, ¬ O p e) ∧ (∀ q, ¬ S p q) ∧ ¬ U p ∧ ¬ Head p) :
    Core S' Fl K O U' D t where
  same := c.same
  look p n := c.look p fun q w => n q (up _ _ w)
  held := c.held
  keys := c.keys
  free := c.free
  used p h := (c.used p h).imp (u p) (Or.imp_right fun ⟨q, w⟩ => ⟨q, up _ _ w⟩)
  good := c.good
  lab := c.lab
  shift p q w := (new p q w).elim (c.shift p q) fun ⟨a, n, m, m'⟩ => ⟨a, .inl (by
    have e : t.1.fixed.lookup p = none := Option.not_isSome_iff_eq_none.1 fun w => (c.used p w).elim m fun w => w.elim m' fun ⟨q, v⟩ => n q v
    exact ⟨e, (c.look p n).elim (·.trans e) (·.1)⟩)⟩
theorem goal_owed (hG : G.Ok) (l : Link G) : Goal k g (.owed l) := fun W z s s' μ lg i co F F' h0 hF => by
  by_cases pl : W.Seals z s l
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun q => pl q.1
  obtain ⟨len, nw, hon, fz, seen, off, pads, ⟨ok, seat, one⟩, y, hy, e0, e1, e2, e3, once, mate⟩ := pl
  have late (j) (m : j ∈ dmates z.fallen l) : (∃ c, pairOf s l j = some (.inl c) ∧ c ∉ s.shownKems) ∧ ∀ h, ∃ u, Has s (cpt s l j h l.sid) h u := by
    obtain ⟨m1, m2, m3, m4⟩ := mate j m
    have d : Dir y.2.2 j (min l.party j) (max l.party j) := by
      rw [Dir, e1]
      rcases le_total l.party j with u | u
      exacts [.inl ⟨min_eq_left u, max_eq_right u⟩, .inr ⟨min_eq_right u, max_eq_left u⟩]
    have part (a : Party G) : y.2.2.task.part a = l.task.part a := by simp [Task.part, Task.number, nw, e3]
    have at' (h) : ∃ c u, pairOf s l j = some (.inl c) ∧ Has s (cpt s l j h l.sid) h u := by
      obtain ⟨p, u, w, hu⟩ := i.lates y hy j m1 m2 _ _ h d
      rcases pt_cases w with ⟨-, c, pc, rfl⟩ | ⟨n, -⟩
      · refine ⟨c, u, m3 ▸ pc, ?_⟩
        simpa only [cpt, ← m3, pc, Option.bind_some, Sum.getLeft?_inl, Option.getD_some, e2, part] using hu
      · exact (n rfl).elim
    exact ⟨let ⟨c, _, u, _⟩ := at' false; ⟨c, u, m4 c u⟩, fun h => let ⟨_, u, _, v⟩ := at' h; ⟨u, v⟩⟩
  have so : SealsOk z.fallen s W.firsts (W.pads.map (·.1)) (l :: W.seals) := List.forall_mem_cons.2
    ⟨⟨len, off, fun l' m => by obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m; exact pads a ma,
      List.forall_mem_cons.2 ⟨fun _ => ⟨rfl, rfl⟩, fun l' m u => ⟨(one l' m u).1, (one l' m u).2.1⟩⟩, fun _ j m => (late j m).1, fun j m => by
        have m' := mem_sdiff.1 (mem_of_mem_erase m)
        by_cases c : j ∈ z.fallen
        · exact let ⟨e, q, _⟩ := seen j (mem_inter.2 ⟨m'.1, c⟩); ⟨e, q⟩
        · exact let ⟨_, q, _⟩ := (late j (mem_erase.2 ⟨(mem_erase.1 m).1, mem_sdiff.2 ⟨m'.1, c⟩⟩)).1; ⟨_, q⟩⟩,
      fun l' m => let ⟨a, b, c, d, e⟩ := i.seals l' m; ⟨a, b, c, List.forall_mem_cons.2 ⟨fun u => ⟨(one l' m u.symm).1.symm, (one l' m u.symm).2.1.symm⟩, d⟩, e⟩⟩
  have up {Fl p q} (u : Seals Fl s W.seals p q) : Seals Fl s (l :: W.seals) p q := let ⟨l', m, u⟩ := u; ⟨l', List.mem_cons_of_mem _ m, u⟩
  let U' (x : Place) : Prop := ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s (l :: W.seals) x q
  have c₁ := seal_more co (S' := Seals z.fallen s (l :: W.seals)) (U' := U') (fun _ _ => up) (fun _ => Or.imp_right fun ⟨q, w⟩ => ⟨q, up w⟩) fun p q u => by
    by_cases old : ∃ q', Seals z.fallen s W.seals p q'
    · obtain ⟨q', v⟩ := old; exact .inl (so.fun (up v) u ▸ v)
    have u' := u
    obtain ⟨l', m, lf, j, mj, h, rfl, rfl⟩ := u'
    obtain rfl : l' = l := (List.mem_cons.1 m).resolve_right fun m' => old ⟨_, l', m', lf, j, mj, h, rfl, rfl⟩
    obtain ⟨c, pc, hid⟩ := (late j mj).1
    refine .inr ⟨⟨rfl, rfl, ?_, fun e => unowned so _ _ e u⟩, fun q' v => old ⟨q', v⟩, ?_, fun w => ?_⟩
    · rintro (w | w)
      · exact absurd w.1 (show (1 : Fin 4) ≠ 2 by decide)
      · exact hid (i.sub _ (by simpa only [cpt, pc, Option.bind_some, Sum.getLeft?_inl, Option.getD_some] using w.2))
    · rintro (((⟨y', hy', j', -, a, b, v, f, -, w⟩ | w) | ⟨_, l₂, m₂, -, j₂, -, h₂, w, -⟩) | ⟨_, l₂, m₂, -, j₂, mj₂, h₂, w, -⟩)
      · exact so.off u hy' w
      · rcases w with w | ⟨_, -, w⟩ <;> exact absurd w.inner.2.1 (show (1 : Fin 4) ≠ 2 by decide)
      · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m₂
        exact pads a ma (enc_all len (congrArg (·.2.2.2) w)).1
      · obtain ⟨a1, a2, a3⟩ := enc_all len (congrArg (·.2.2.2) w)
        obtain ⟨-, tt, seat₂⟩ := one l₂ m₂ a1.symm
        have in₂ := mem_sdiff.1 (mem_of_mem_erase mj₂); have in₁ := mem_sdiff.1 (mem_of_mem_erase mj)
        rw [tt] at a2 a3
        have st : l₂.party ∉ z.fallen ∧ j₂ ∉ z.fallen := by
          rcases ends_eq hG ok seat in₁.1 seat₂ (tt ▸ in₂.1) a2 a3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
          exacts [⟨lf, in₁.2⟩, ⟨in₁.2, lf⟩]
        exact old ⟨_, l₂, m₂, st.1, j₂, mem_erase.2 ⟨(mem_erase.1 mj₂).1, mem_sdiff.2 ⟨in₂.1, st.2⟩⟩, h₂, w, rfl⟩
    · exact label_off (v := "pad") (by decide) (by decide) (by decide) w.2
  let Mid := PMid (Seals z.fallen s (l :: W.seals)) z.fallen (keysOf W) (Place.Owners z.fallen s W.firsts (Place.padsOf W z.fallen s)) U' (Pend z.fallen W) s
  have loop := Sim.mapM (k := k) (g := g) (x := .owed l) (f := repOne false l) (f' := repOne true l) ((l.task.parties.erase l.party).sort (· ≤ ·))
    (fun d t => (∀ y ∈ d, y.2.1 = y.2.2) ∧ Mid t) fun d j rest e => Sim.of fun t ⟨a, p⟩ => by
      have m : j ∈ l.task.parties.erase l.party := (mem_sort (· ≤ ·)).1 (by rw [← e]; simp)
      refine (sim_rep ?_).mono (fun t' (q : t' = t) => q ▸ p) fun v v' t₁ ⟨e₁, p₁⟩ => ⟨fun w hw => ?_, p₁⟩
      · by_cases c : j ∈ z.fallen
        · exact .inl ⟨fz ▸ c, seen j (mem_inter.2 ⟨(mem_erase.1 m).2, c⟩)⟩
        have m' : j ∈ dmates z.fallen l := mem_erase.2 ⟨(mem_erase.1 m).1, mem_sdiff.2 ⟨(mem_erase.1 m).2, c⟩⟩
        have o (h) : Seals z.fallen s (l :: W.seals) (cpt s l j h l.ctx) (cpt s l j h l.sid) := ⟨l, List.mem_cons_self, hon, j, m', h, rfl, rfl⟩
        exact .inr ⟨fz ▸ c, let ⟨b, u, _⟩ := (late j m').1; ⟨b, u⟩, fun h => ⟨o h, fun q u => so.fun (o h) u, (late j m').2 h⟩⟩
      · rcases List.mem_append.1 hw with hw | hw
        exacts [a w hw, by rw [List.mem_singleton.1 hw]; exact e₁]
  refine (Sim.map (f := List.sum) (f' := List.sum) (Q := fun v v' t => v = v' ∧ Mid t) (loop.mono (fun _ h => h) ?_))
    z lg (s, s', μ) ⟨by simp, c₁, .refl _⟩ F F' fun v v' t lg₁ ⟨e, c₂, g₂⟩ => ?_
  · rintro _ _ t ⟨d, -, rfl, rfl, a, p⟩
    exact ⟨congrArg _ (List.map_congr_left a), p⟩
  subst e
  have ps : t.1.pairs = s.pairs := by rw [g₂.1]
  have ns : t.1.names = s.names := by rw [g₂.1]
  have sk : t.1.shownKems = s.shownKems := by rw [g₂.1]
  have i₁ := i.pass (W' := W) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (.refl z) rfl (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₂.2
    (by rw [g₂.1]; exact i.counted) (fun _ => .inl) (List.Subset.refl _) (fun c m => .inl (by rwa [g₂.1] at m)) ⟨by rw [g₂.1], sk⟩
  refine hF v z t lg₁ ⟨i₁.seated, i₁.counted, i₁.seeded, i₁.pairs, i₁.range, i₁.seeds, i₁.shown, i₁.named, i₁.dith, i₁.owned, i₁.sub, i₁.quiet,
    i₁.pads, i₁.lates, (SStable.of_eq ps).ok (fun _ _ _ _ => by simp only [pairOf, ps]) so sk, i₁.ties, i₁.powned,
    List.forall_mem_cons.2 ⟨⟨List.forall_mem_cons.2 ⟨fun _ => rfl, fun l' m u => (once l' m u).elim⟩, fz.le, y, hy, e0, e1, e2, ⟨nw, e3, ok, seat⟩, fun j m => ?_⟩,
      fun l' m => ⟨List.forall_mem_cons.2 ⟨fun u => (once l' m u.symm).elim, (i₁.sealed l' m).1⟩, (i₁.sealed l' m).2⟩⟩, i₁.wides⟩ ?_
  · obtain ⟨a, b, c, -⟩ := mate j (fz ▸ m)
    exact ⟨a, b.1, by simpa only [pairOf, ps] using c⟩
  · show Core (Seals z.fallen t.1 (l :: W.seals)) z.fallen (keysOf W) (Place.Owners z.fallen t.1 W.firsts (Place.padsOf W z.fallen t.1))
      (fun x => ((Pts t.1 W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ t.1 (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ t.1 (l :: W.seals) x q) (Pend z.fallen W) t
    unfold Place.Owners Place.padsOf
    rw [(Stable.of_eq ps ns).owns, (Stable.of_eq ps ns).pts, (PStable.of_eq (F := z.fallen) ps).owns, (PStable.of_eq (F := ∅) ps).owns,
      (SStable.of_eq (F := z.fallen) ps).seals, (SStable.of_eq (F := ∅) ps).seals]
    exact c₂
end MoulinHelped.Adaptive.OnBytes.Fast.Link
