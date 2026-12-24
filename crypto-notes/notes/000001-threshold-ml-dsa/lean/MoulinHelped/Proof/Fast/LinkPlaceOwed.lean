import MoulinHelped.Proof.Fast.LinkPlacePad
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place
open Moulin.Engine (nth)
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {x : Vault G} {s s₀ : HiddenStore G} {l : Link G} {j : Party G} {h : Bool} {y : Bytes}
  {S : Place → Place → Prop} {K : List (SessionId G)} {O : Place → Ent G → Prop} {U D : Place → Prop}

def lateAt (l : Link G) (y : Bytes) (j : Party G) (h : Bool) : Low G Drawn :=
  safely (.onlinePad (l.keys j) [y, l.task.part (min l.party j), l.task.part (max l.party j)] h)
theorem signed_two (y : Bytes) (j : Party G) : l.signed y j = lateAt l y j false >>= fun v => lateAt l y j true >>= fun w => pure (piece l j v w) := by
  unfold MoulinHelped.Link.signed
  simp only [lateAt, seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]; rfl
theorem piece_plus (v w u u' : Drawn) : piece l j (plus false v u) (plus true w u') - piece l j u u' = piece l j v w := by
  funext n
  have a : (((nth (plus false v u) n : ℕ) : Fp), ((nth (plus true w u') n : ℕ) : Fq)) =
      ((((nth v n : ℕ) : Fp), ((nth w n : ℕ) : Fq)) : Twin) + (((nth u n : ℕ) : Fp), ((nth u' n : ℕ) : Fq)) := by
    unfold nth; split_ifs
    · exact Prod.ext ((ZMod.natCast_mod _ _).trans (Nat.cast_add ..)) ((ZMod.natCast_mod _ _).trans (Nat.cast_add ..))
    · simp
  simp only [piece, Pi.sub_apply, a, mul_add, add_sub_cancel_right]
theorem sim_open {b} (po : pairOf s l j = some (.inr b)) (gr : Grow s s₀) : Sim k g x (lateAt l y j h) (lateAt l y j h) (PMid S K O U D s₀)
    fun v v' t => v = v' ∧ PMid S K O U D s₀ t := Sim.of fun t ⟨c, gt⟩ => by
  have ps : t.1.pairs = s.pairs := by rw [(gr.trans gt).1]
  have ps' : t.2.1.pairs = s.pairs := by rw [c.same, ps]
  refine sim_same (by simp) ((fun u i => u.draw (modulus h) i) <$> HiddenStore.prfAt 1 (.inr b) "pad"
    ([y, l.task.part (min l.party j), l.task.part (max l.party j)] ++ [le 8 (modulus h)])) ?_ ?_ fun v => ⟨rfl, c, gt⟩
  · simp only [HiddenStore.answer, ps, getD_of po, Sum.elim_inr, HiddenStore.drawn, Functor.map_map]
  · simp only [HiddenStore.answer, ps', getD_of po, Sum.elim_inr, HiddenStore.drawn, Functor.map_map]
theorem sim_signed {b} (po : pairOf s l j = some (.inr b)) (gr : Grow s s₀) : Sim k g x (l.signed y j) (l.signed y j) (PMid S K O U D s₀)
    fun v v' t => v = v' ∧ PMid S K O U D s₀ t := by
  rw [signed_two]
  exact (sim_open po gr).bind fun v v' => Sim.of fun t ⟨e, p⟩ => ((sim_open po gr).mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind
    fun w w' => Sim.pure fun t₂ ⟨e', p'⟩ => ⟨by rw [e, e'], p'⟩
theorem sim_shift {c u} (po : pairOf s l j = some (.inl c)) (gr : Grow s s₀) (o : S (cpt s l j h l.ctx) (cpt s l j h l.sid))
    (one : ∀ q, S (cpt s l j h l.ctx) q → q = cpt s l j h l.sid) (hq : Has s (cpt s l j h l.sid) h u) :
    Sim k g x (lateAt l l.ctx j h) (lateAt l l.ctx j h) (PMid S K O U D s₀) fun v w t => v = plus h w u ∧ PMid S K O U D s₀ t :=
  Sim.of fun t ⟨co, gt⟩ => .atom fun t' q F F' hF => by
    subst q
    have ps : t'.1.pairs = s.pairs := by rw [(gr.trans gt).1]
    have ps' : t'.2.1.pairs = s.pairs := by rw [co.same, ps]
    have := draws_shift (g := g) co o one (hq.grow (gr.trans gt)) F F' fun w t₁ c₁ g₁ => hF _ w t₁ ⟨rfl, c₁, gt.trans g₁⟩
    simp only [cpt, po, Option.bind_some, Sum.getLeft?_inl, Option.getD_some] at this
    simp only [Linking.plain, HiddenStore.answer, ps, ps', getD_of po, Sum.elim_inl]
    exact this
theorem sim_stated {c u} (po : pairOf s l j = some (.inl c)) (gr : Grow s s₀) (hq : Has s (cpt s l j h y) h u) :
    Sim k g x (lateAt l y j h) (pure ()) (PMid S K O U D s₀) fun v _ t => v = u ∧ PMid S K O U D s₀ t :=
  Sim.of fun t ⟨co, gt⟩ => Sim.unsample (.lone fun t' q F F' hF => by
    subst q
    have ps : t'.1.pairs = s.pairs := by rw [(gr.trans gt).1]
    have := (hq.grow (gr.trans gt)).1
    simp only [cpt, po, Option.bind_some, Sum.getLeft?_inl, Option.getD_some] at this
    simp only [Linking.plain, HiddenStore.answer, ps, getD_of po, Sum.elim_inl, HiddenStore.draws, this, fixed_pure, avg_pure]
    exact hF u () t' ⟨rfl, co, gt⟩)
def repOne (ideal : Bool) (l : Link G) (j : Party G) : Low G Vals := do
  let x ← l.signed l.ctx j
  (x - ·) <$> if ¬ ideal ∨ j ∈ G.corrupt then l.signed l.sid j else pure 0
theorem sim_rep (hj : j ∈ G.corrupt ∧ (∃ b, pairOf s l j = some (.inr b)) ∨ j ∉ G.corrupt ∧ (∃ c, pairOf s l j = some (.inl c)) ∧ ∀ h,
      S (cpt s l j h l.ctx) (cpt s l j h l.sid) ∧ (∀ q, S (cpt s l j h l.ctx) q → q = cpt s l j h l.sid) ∧ ∃ u, Has s (cpt s l j h l.sid) h u) :
    Sim k g x (repOne false l j) (repOne true l j) (PMid S K O U D s) fun v v' t => v = v' ∧ PMid S K O U D s t := by
  have gr := Grow.refl s
  rcases hj with ⟨c, b, po⟩ | ⟨c, ⟨b, po⟩, sh⟩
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
theorem goal_owed (l : Link G) : Goal k g (.owed l) := fun W z s s' μ lg i co F F' h0 hF => by
  by_cases pl : W.Seals s l
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun q => pl q.1
  obtain ⟨len, nw, seen, off, pads, one, y, hy, e1, e2, e3, mate⟩ := pl
  have late (j) (m : j ∈ dmates l) : (∃ c, pairOf s l j = some (.inl c)) ∧ ∀ h, ∃ u, Has s (cpt s l j h l.sid) h u := by
    obtain ⟨m1, m2, m3⟩ := mate j m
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
    exact ⟨let ⟨c, _, u, _⟩ := at' false; ⟨c, u⟩, fun h => let ⟨_, u, _, v⟩ := at' h; ⟨u, v⟩⟩
  have so : SealsOk s W.firsts (W.pads.map (·.1)) (l :: W.seals) := List.forall_mem_cons.2
    ⟨⟨len, off, fun l' m _ _ => by obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m; exact pads a ma,
      List.forall_mem_cons.2 ⟨fun _ => rfl, one⟩, fun j m => (late j m).1⟩, fun l' m => let ⟨a, b, c, d, e⟩ := i.seals l' m
      ⟨a, b, c, List.forall_mem_cons.2 ⟨fun u => (one l' m u.symm).symm, d⟩, e⟩⟩
  have up {p q} (u : Seals s W.seals p q) : Seals s (l :: W.seals) p q := let ⟨l', m, u⟩ := u; ⟨l', List.mem_cons_of_mem _ m, u⟩
  have c₁ := Core.seal co (S' := Seals s (l :: W.seals)) (fun _ _ => up) fun p q u => by
    by_cases old : ∃ q', Seals s W.seals p q'
    · obtain ⟨q', v⟩ := old; exact .inl (so.fun (up v) u ▸ v)
    refine .inr ⟨⟨u.one.1, u.one.2, fun e => unowned so p q e u⟩, fun q' v => old ⟨q', v⟩, ?_⟩
    rintro ((⟨y', hy', j', -, a, b, v, f, -, w⟩ | ⟨_, _, -, _, _, -, _, -, w⟩) | ⟨_, w⟩)
    · exact so.off u hy' w
    · have := u.one.1; rw [w] at this; cases this
    · exact so.pad u w
  have loop := Sim.mapM (k := k) (g := g) (x := .owed l) (f := repOne false l) (f' := repOne true l) ((l.task.parties.erase l.party).sort (· ≤ ·))
    (fun d t => (∀ y ∈ d, y.2.1 = y.2.2) ∧ PMid (Seals s (l :: W.seals)) (keysOf W) (Owners s W.firsts (padsOf W s))
      (Used s W.firsts (Diths W.seconds) (padsOf W s)) (Diths W.seconds) s t) fun d j rest e => Sim.of fun t ⟨a, p⟩ => by
      have m : j ∈ l.task.parties.erase l.party := (mem_sort (· ≤ ·)).1 (by rw [← e]; simp)
      refine (sim_rep ?_).mono (fun t' (q : t' = t) => q ▸ p) fun v v' t₁ ⟨e₁, p₁⟩ => ⟨fun w hw => ?_, p₁⟩
      · by_cases c : j ∈ G.corrupt
        · exact .inl ⟨c, seen j (mem_inter.2 ⟨(mem_erase.1 m).2, c⟩)⟩
        have m' : j ∈ dmates l := mem_erase.2 ⟨(mem_erase.1 m).1, mem_sdiff.2 ⟨(mem_erase.1 m).2, c⟩⟩
        have o (h) : Seals s (l :: W.seals) (cpt s l j h l.ctx) (cpt s l j h l.sid) := ⟨l, List.mem_cons_self, j, m', h, rfl, rfl⟩
        exact .inr ⟨c, (late j m').1, fun h => ⟨o h, fun q u => so.fun (o h) u, (late j m').2 h⟩⟩
      · rcases List.mem_append.1 hw with hw | hw
        exacts [a w hw, by rw [List.mem_singleton.1 hw]; exact e₁]
  refine (Sim.map (f := List.sum) (f' := List.sum) (Q := fun v v' t => v = v' ∧ PMid (Seals s (l :: W.seals)) (keysOf W)
    (Owners s W.firsts (padsOf W s)) (Used s W.firsts (Diths W.seconds) (padsOf W s)) (Diths W.seconds) s t) (loop.mono (fun _ h => h) ?_))
    z lg (s, s', μ) ⟨by simp, c₁, .refl _⟩ F F' fun v v' t lg₁ ⟨e, c₂, g₂⟩ => ?_
  · rintro _ _ t ⟨d, -, rfl, rfl, a, p⟩
    exact ⟨congrArg _ (List.map_congr_left a), p⟩
  subst e
  have ps : t.1.pairs = s.pairs := by rw [g₂.1]
  have ns : t.1.names = s.names := by rw [g₂.1]
  have i₁ := i.pass (W' := W) rfl rfl ⟨rfl, rfl⟩ (.of_eq (z' := z) rfl) (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₂.2
    (by rw [g₂.1]; exact i.counted) (fun _ => .inl) (List.Subset.refl _) fun c m => .inl (by rwa [g₂.1] at m)
  refine hF v z t lg₁ ⟨i₁.seated, i₁.counted, i₁.seeded, i₁.pairs, i₁.range, i₁.seeds, i₁.shown, i₁.named, i₁.dith, i₁.pads, i₁.lates,
    (SStable.of_eq ps).ok so⟩ ?_
  show Core (Seals t.1 (l :: W.seals)) (keysOf W) (Owners t.1 W.firsts (padsOf W t.1)) (Used t.1 W.firsts (Diths W.seconds) (padsOf W t.1)) _ t
  unfold Owners Used padsOf
  rw [(Stable.of_eq ps ns).owns, (Stable.of_eq ps ns).pts, (PStable.of_eq ps).owns, (SStable.of_eq ps).seals]; exact c₂
end MoulinHelped.Fast.Link
