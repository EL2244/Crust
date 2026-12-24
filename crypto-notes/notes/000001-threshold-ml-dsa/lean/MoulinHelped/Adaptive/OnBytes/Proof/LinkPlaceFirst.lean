import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceArc
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Fast.Link
open scoped ENNReal
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {e : ℕ} {r : Broadcast G}
  {p : Private G} {W : Watch G} {z : Stand G} {j a b : Party G} {F₀ : Finset (Party G)}

def Local (k : Kit G) (g : Fixed) (x : Vault G) (q : Low G β) : Prop :=
  ∀ s', ∃ ν : PMF (β × HiddenStore G), ∀ z T H, rr k g x q (z, s', T) H = avg ν fun y => H (y.1, z, y.2, T)
theorem Local.pure (v : β) : Local k g x (Pure.pure v) := fun s' => ⟨.pure (v, s'), fun _ _ _ => by rw [rr_pure, avg_pure]⟩
theorem Local.safely (y : SecretCall G) : Local k g x (OnBytes.safely y) := fun s' => ⟨fixed (gc g) (s'.answer k y), fun z T _ => rr_safely k g x y (z, s', T) _⟩
theorem Local.bind {q : Low G β} {f : β → Low G γ} (h : Local k g x q) (h' : ∀ v, Local k g x (f v)) : Local k g x (q >>= f) := fun s' => by
  obtain ⟨ν, e⟩ := h s'
  choose ν' e' using h'
  exact ⟨ν.bind fun y => ν' y.1 y.2, fun z T H => by simp only [rr_bind, e, e', avg_bind']⟩
theorem Local.mapM {f : ι → Low G β} (h : ∀ i, Local k g x (f i)) (L : List ι) : Local k g x (L.mapM f) := by
  induction L with
  | nil => exact .pure _
  | cons i L ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => .pure _
theorem local_arcs (L : List (Party G)) : Local k g x (L.mapM (pairArcs l)) := by
  have o (j a b u h) : Local k g x (one l j a b u h) := by
    unfold one; split_ifs
    exacts [.safely _, .safely _, .pure _]
  have arc (j a b) : Local k g x (l.streamsFor j a b) := Local.bind (.mapM (fun u => Local.bind (Local.bind (o _ _ _ u false) fun _ => .pure _)
    fun _ => Local.bind (o _ _ _ u true) fun _ => .pure _) _) fun _ => .pure _
  exact .mapM (fun j => Local.bind (Local.bind (arc j l.party j) fun _ => .pure _) fun _ => Local.bind (arc j j l.party) fun _ => .pure _) _
theorem half_both {v w : Drawn} : (InRange false v → halfOf false (both v w) = v) ∧ (InRange true w → halfOf true (both v w) = w) :=
  ⟨fun r => funext fun n => ZMod.val_cast_of_lt (r n), fun r => funext fun n => ZMod.val_cast_of_lt (r n)⟩
theorem Arcs.told {A s₁} (h : Arcs s F₀ l j a b A s₁) (q : pt s₁ l j = pt s l j) : Told s₁ l j a b A := fun u f o ne w => by
  obtain ⟨v, v', e, h1, h2⟩ := h u
  rw [q] at w; rw [e]
  cases f
  · have := h1.1 o w (.inr ne); rwa [half_both.1 this.2]
  · have := h2.1 o w (.inr ne); rwa [half_both.2 this.2]
theorem mask_eq {R K D S L P I A} {Pu Qu : Place → Prop} {t : Tri G} (sc : Scene R s F₀ K D S L P e I l) (m : j ∈ others l) (d : Dir l j a b) (pl : Placed F₀ l j)
    (c : Core R F₀ K (Owners F₀ s L P) (fun x => ((Pts s L x ∨ S x) ∨ Pu x) ∨ Qu x) D t) (h : Arcs s F₀ l j a b A t.1) {T} (hT : T ∈ t.2.2.support) :
    mask l j a b (tab T I a b) = A := by
  obtain ⟨⟨c₁, pc⟩, rc⟩ := (sc.range j m).2.2 pl
  have val {u f v} (q : Got s F₀ l j a b u f v t.1) : v = if (pt s l j a b u f).isSome then halfOf f (tab T I a b u) else 0 := by
    cases w : pt s l j a b u f with
    | none => exact q.2 pl w
    | some o =>
      obtain ⟨v', e', hv⟩ := c.held o (I, a, b, u, f) _ (.inl ⟨_, sc.mem, j, m, pl, d, rfl, w⟩) (q.1 o w (.inl pl)).1
      simp only [Prod.mk.injEq, Stated.draws.injEq] at e'
      exact e'.1.2.trans (hv T hT).symm
  funext u n
  obtain ⟨v, w, q, h1, h2⟩ := h u
  rw [q, val h1, val h2]
  unfold mask both
  by_cases late : u = .online
  · simp [pt, ptOf, late, pc, halfOf]
  by_cases pa : j ∈ l.task.partners l.party
  · obtain ⟨c₂, rc⟩ := rc pa
    simp only [pt, ptOf, late, pa, rc, if_true, if_false, Option.bind_some, Sum.getLeft?_inl, Option.isSome_map]
    congr 1 <;> split_ifs <;> simp [halfOf]
  · simp [pt, ptOf, late, pa, runOf]; rfl
theorem Core.rekey {S Fl K K' O U D} {t : Tri G} (c : Core S Fl K O U D t) (h : ∀ J, J ∈ K ↔ J ∈ K') : Core S Fl K' O U D t :=
  ⟨c.same, c.look, c.held, fun T m J => (c.keys T m J).trans (h J), c.free, c.used, c.good, c.lab, c.shift⟩
theorem Arcs.has {A s₁ u f o} (h : Arcs s F₀ l j a b A s₁) (pl : Placed F₀ l j) (w : pt s l j a b u f = some o) : (s₁.fixed.lookup o).isSome := by
  obtain ⟨v, v', -, h1, h2⟩ := h u
  cases f
  exacts [by rw [(h1.1 o w (.inl pl)).1]; rfl, by rw [(h2.1 o w (.inl pl)).1]; rfl]
theorem goal_first (ok : G.Ok) (h : l.runBelow = .inl e) (n1 : l.n = 1) : Goal k g (.step l r p) := fun W z s s' μ lg i c F F' h0 hF => by
  by_cases fine : W.Places z s (.step l r p) .quiet ∧ W.Steps z (.step l r p)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun q => fine ⟨(places_early h _ _).1 q.1, q.2⟩
  obtain ⟨pl, st⟩ := fine
  obtain ⟨⟨rid, off, sl⟩, new, nd, un, fr⟩ := (pl.1 e h).1 n1
  have stand : l.party ∉ z.fallen := (pl.1 e h).2.2.1
  simp only [Watch.Steps, h, Sum.elim_inl] at st
  obtain ⟨a, ha, -, seat, tt, tok, len, hear, -, first, -, wd, -⟩ := st
  have nw : l.wide = none := Option.not_isSome_iff_eq_none.1 fun q => by have := (wd.1 q).1; omega
  have fa := (first n1).2.2.2
  set I := ridOf l.task r with hI
  have nt (v) : Alike { W with firsts := (e, I, l) :: W.firsts } (W.note z s (.step l r p) v) ∧
      (W.note z s (.step l r p) v).seeded = W.seeded := by simp [Alike, Watch.note, shortOf, sentOf, h, n1, hI, nw]
  have cond {j} (m : j ∈ others l) (y) (hy : y ∈ (e, I, l) :: W.firsts) (j') (m' : j' ∈ others y.2.2) (q : (y.1, j') ≠ (e, j)) :
      Cond z.fallen s (e, I, l) j y j' := by
    have := (fr j m).2.2.2.2 y hy j' m' q
    by_cases w : Placed z.fallen l j ∧ Placed z.fallen y.2.2 j' ∧ y.2.1 = I ∧ y.2.2.party = j ∧ j' = l.party
    · rw [if_pos w] at this
      exact ⟨(if_pos w).mpr this, fun _ u => ((mem_others tok).1 m).1 (w.2.2.2.1.symm.trans u.2)⟩
    · rw [if_neg w] at this
      exact ⟨(if_neg w).mpr fun p => ⟨this.1, this.2.1 p⟩, this.2.2⟩
  have P : Pairs z.fallen s ((e, I, l) :: W.firsts) := by
    refine ⟨List.forall_mem_cons.2 ⟨⟨rfl, tok, rid, seat ▸ tt ▸ i.seated.1 a (List.mem_of_getElem? ha)⟩, i.pairs.1⟩, fun y hy y' hy' => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨fun q => (List.mem_cons.1 hy').elim Eq.symm fun m => (new y' m q.symm).elim, fun j m => cond m y' hy'⟩
    rcases List.mem_cons.1 hy' with rfl | hy'
    · exact ⟨fun q => (new y hy q).elim, fun j m j' m' q => Cond.symm (cond m' y (List.mem_cons_of_mem _ hy) j m q.symm)⟩
    · exact i.pairs.2 y hy y' hy'
  have here : (e, I, l) ∈ (e, I, l) :: W.firsts := List.mem_cons_self
  have po : PadsOk z.fallen s ((e, I, l) :: W.firsts) (W.pads.map (·.1)) := ⟨i.pads.len, fun l' m np j mj => ⟨(i.pads.hid l' m np j mj).1,
      List.forall_mem_cons.2 ⟨by obtain ⟨y, my, rfl⟩ := List.mem_map.1 m; exact off y my, (i.pads.hid l' m np j mj).2⟩⟩, i.pads.twins,
    List.forall_mem_cons.2 ⟨fun q => (by
      have := congrFun q l.party
      simp only [hI, ridOf, if_pos (show l.party ∈ l.task.parties ∪ l.task.receivers from (P.1 _ here).2.2.2)] at this
      cases this), i.pads.real⟩, i.pads.range⟩
  have so : SealsOk z.fallen s ((e, I, l) :: W.firsts) (W.pads.map (·.1)) W.seals := fun l' m => let ⟨a, b, c⟩ := i.seals l' m
    ⟨a, List.forall_mem_cons.2 ⟨sl l' m, b⟩, c⟩
  have sc : Scene (Seals z.fallen s W.seals) s z.fallen (I :: keysOf W) (Pend z.fallen { W with firsts := (e, I, l) :: W.firsts }) (Samp W)
      ((e, I, l) :: W.firsts) (padsOf W z.fallen s) e I l := by
    refine ⟨ok, P, here, List.mem_cons_self, fun _ q => q.side.2, fun j m => ⟨(fr j m).1, (fr j m).2.1, fun q =>
      ⟨(((fr j m).2.2.2.1 q).1).imp fun _ u => u.1, ((fr j m).2.2.2.1 q).2⟩⟩, fun j m a b u f o d w sh => ?_,
      fun _ _ o => po.apart o here, fun _ _ o _ _ _ _ _ w => (so.off o here w).elim⟩
    rcases sh with sh | sh
    swap
    · rcases pt_cases w with ⟨-, c, q, rfl⟩ | ⟨-, c, y, -, -, rfl⟩
      · refine ⟨fun p1 => ?_, nofun⟩
        obtain ⟨c', q', n⟩ := ((fr j m).2.2.2.1 p1).1
        rw [q] at q'; cases q'
        exact (n (i.sub _ sh.2)).elim
      · exact absurd sh.1 (show (2 : Fin 4) ≠ 1 by decide)
    obtain ⟨ne, rn, -⟩ := pt_two w sh.1
    obtain q | ⟨y, hy, ⟨j', m', q⟩ | ⟨q, -⟩⟩ := i.shown _ sh.2
    · exact ((fr j m).2.2.1.2 _ q rn).elim
    swap; · exact ((fr j m).2.2.1.1 _ ((i.seeds y hy).2.1 q) rn).elim
    have := (fr j m).2.2.2.2 y (List.mem_cons_of_mem _ hy) j' m' fun u => new y hy (Prod.mk.inj u).1
    split_ifs at this with u
    swap; · exact (this.1 _ rn q).elim
    obtain ⟨p1, p2, b1, b2, b3⟩ := u
    have d' : Dir y.2.2 j' a b := by simpa only [Dir, b2, b3, or_comm] using d
    rw [P.ent_inj here (List.mem_cons_of_mem _ hy) m m' d d' p1 p2 b1] at w
    exact ⟨fun _ => i.owned o (y.2.1, a, b, u, f) ⟨y, hy, j', m', p2, d', rfl, w⟩, fun _ => p1⟩
  let law (T : Tabs G) := if T.lookup I = none then (unif (Table G)).map fun a => (I, a) :: T else PMF.pure T
  have c₀ : Core (Seals z.fallen s W.seals) z.fallen (I :: keysOf W) (Owners z.fallen s W.firsts (padsOf W z.fallen s))
      (fun x => ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q) (Pend z.fallen W) (s, s', μ.bind law) := by
    by_cases q : I ∈ keysOf W
    · rw [show μ.bind law = μ from (bind_congr_on fun T m => if_neg fun w => by simpa [w] using (c.keys T m I).2 q).trans (PMF.bind_pure μ)]
      exact c.rekey fun J => ⟨List.mem_cons_of_mem _, fun w => (List.mem_cons.1 w).elim (· ▸ q) id⟩
    · rw [show μ.bind law = grown μ I from bind_congr_on fun T m => if_pos (Option.not_isSome_iff_eq_none.1 fun w => q ((c.keys T m I).1 w))]
      exact Core.grown c q fun o e' u b2 => u.elim (fun ⟨y, hy, _, _, _, _, b1, _⟩ =>
        (q (List.mem_append_left _ (b2 ▸ b1 ▸ List.mem_map_of_mem hy))).elim) fun u => ((po.apart u here).1 b2).elim
  have c₁ := c₀.mono (O' := Owners z.fallen s ((e, I, l) :: W.firsts) (padsOf W z.fallen s))
    (U' := fun x => ((Pts s ((e, I, l) :: W.firsts) x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q)
    (D' := Pend z.fallen { W with firsts := (e, I, l) :: W.firsts })
    (fun _ _ => Or.imp_left fun ⟨y, hy, q⟩ => ⟨y, List.mem_cons_of_mem _ hy, q⟩) (fun o e' u => by
      rcases u with ⟨y, hy, j, m, p1, d, b1, w⟩ | u
      swap; · exact .inl (.inr u)
      rcases List.mem_cons.1 hy with rfl | hy'
      swap; · exact .inl (.inl ⟨y, hy', j, m, p1, d, b1, w⟩)
      refine (Option.eq_none_or_eq_some _).symm.imp_left fun ⟨v, q⟩ => ?_
      rcases c.used o (by rw [q]; rfl) with (((⟨y', hy', j', m', a', b', u', f', d', w'⟩ | q) | ⟨_, q⟩) | ⟨_, q⟩) | q | ⟨_, q⟩
      · obtain ⟨q, -, p2⟩ := P.pt_inj ok here (List.mem_cons_of_mem _ hy') m m' d d' (.inl p1) w w'
        simp only [Prod.mk.injEq] at q
        obtain ⟨q1, q2, q3, q4, q5⟩ := q
        exact .inl ⟨y', hy', j', m', p2, q2 ▸ q3 ▸ d', b1.trans q1, by rw [q2, q3, q4, q5]; exact w'⟩
      · exact ((pt_facts w).2.1 q.side.2).elim
      · obtain ⟨l', ml', -, j', -, h', rfl, -⟩ := q
        rcases pt_cases w with ⟨-, c', -, q⟩ | ⟨-, c', w', -, -, q⟩ <;> simp only [ppt, Prod.mk.injEq] at q
        · obtain ⟨y', my', rfl⟩ := List.mem_map.1 ml'; exact (off y' my' (enc_pad (po.len _ ml') q.2.2.2).1).elim
        · exact absurd q.1 (by decide)
      · exact (so.off_any q here w).elim
      · exact ((pt_facts w).2.2.head q).elim
      · exact (so.off q here w).elim)
    (fun _ => Or.imp_left (Or.imp_left (Or.imp_left fun ⟨y, hy, q⟩ => ⟨y, List.mem_cons_of_mem _ hy, q⟩)))
    (fun _ => Or.imp_right fun ⟨w, m, u, ⟨y, hy, q⟩, v⟩ => ⟨w, m, u, ⟨y, List.mem_cons_of_mem _ hy, q⟩, v⟩) labels_owners (unowned so)
  have loop := sim_loop (k := k) (g := g) (x := .step l r p) (Pu := fun x => ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) (Qu := fun x => ∃ q, Seals ∅ s W.seals x q) sc (fun j => decide (j ∈ l.apart)) (fun j m => by
    have := fa j m; simp only [Placed, decide_eq_true_eq]; tauto) (others l) (fun _ m => m) (Grow.refl s)
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  simp only [step_eq h nw, nw, n1, show ¬ (1 = 2) by decide, false_and, true_and, false_or, true_or, decide_true, Option.isSome_none,
    List.filter_true, LawfulMonad.pure_bind, if_false, not_true, Bool.false_eq_true, not_false_eq_true, rr_reply, avg_pure, fixed_pure,
    rl_bind, rr_bind, rl_reply]
  obtain ⟨ν, hν⟩ := local_arcs (k := k) (g := g) (x := .step l r p) (l := l) ((others l).filter fun j => decide (j ∈ l.apart)) s'
  refine (loop z lg (s, s', μ.bind law) ⟨c₁, .refl _⟩ _ (fun b => heed g z e r p (filledAt l (tab b.2.2.2 I) (b.1.lookup ·)) [] 0
    fun v => F' (v.1, v.2, b.2.2)) ?_).trans_eq (by
      simp only [hν, avg_bind']; exact congrArg _ (funext fun T => avg_comm ..))
  rintro res res' t lg₁ ⟨⟨c₂, g₂⟩, all⟩
  dsimp only
  refine heed_le (fun T m => funext fun j => ?_) fun v m => ?_
  · unfold filledAt
    by_cases mj : j ∈ others l
    · obtain ⟨A, q1, q2, q3, q4⟩ := (all j).1 mj
      dsimp only; rw [q1, q2]; split_ifs with p1 p2
      · rw [mask_eq sc mj (.inl ⟨rfl, rfl⟩) p1 c₂ q3 m, mask_eq sc mj (.inr ⟨rfl, rfl⟩) p1 c₂ q4 m]; rfl
      · exact (p2 ⟨n1, mj⟩).elim
      all_goals rfl
    · simp [(all j).2 mj, mj]
  have kz := leaves_fixed _ (reply_kept ..) v m
  obtain ⟨a', ha', -, q⟩ := leaves_fixed _ (reply_runs ha ..) v m
  replace q := (if_pos (hear (by omega))).mp q
  have ps : t.1.pairs = s.pairs := by rw [g₂.1]
  have ns : t.1.names = s.names := by rw [g₂.1]
  have i₁ := i.pass (W' := W) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ kz.1 kz.2 (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₂.2 (by rw [g₂.1]; exact i.counted)
    (fun _ => .inl) (List.Subset.refl _) (fun c m => .inl (by rwa [g₂.1] at m)) (by rw [g₂.1]; exact ⟨rfl, rfl⟩)
  have stb : Stable s t.1 ((e, I, l) :: W.firsts) := .of_eq ps ns
  obtain ⟨al, f3⟩ := nt v.1
  have fz := kz.fallen
  refine hF v.1 v.2 t lg₁ ?_ (fz ▸ CoreAt.pass (W := { W with firsts := (e, I, l) :: W.firsts }) c₂ stb ⟨.of_eq ps, .of_eq ps⟩ (.of_eq ps) (.of_eq ps) al)
  obtain ⟨f1, f2, f4, f5, f6, f7⟩ := al
  simp only at f1 f2 f4 f5 f6 f7
  refine ⟨i₁.seated, i₁.counted, f3 ▸ i₁.seeded, f1 ▸ fz ▸ stb.pairs P, ?_, ?_, fun c m => ?_, ?_, ?_, ?_, i₁.sub, ?_,
    by rw [f1, f6, fz]; exact (PStable.of_eq ps).ok po (by rw [g₂.1]) (by rw [ps]), ?_, by rw [f1, f6, f7, fz]; exact SStable.ok (fun _ _ _ _ => by simp only [pairOf, ps]) (.of_eq ps) so (by rw [g₂.1]),
    by rw [f6]; exact i₁.ties, by rw [f6]; exact i₁.powned, by rw [f1, f7]; exact fun l' m => (i₁.sealed l' m).imp_right (And.imp_right fun ⟨y, hy, b⟩ => ⟨y, List.mem_cons_of_mem _ hy, b⟩), ?_⟩
  · rw [f1, f3]
    exact List.forall_mem_cons.2 ⟨fun j m => ⟨ps ▸ (fr j m).1, ns ▸ (fr j m).2.1, (stb _ here j m).2 ▸ (fr j m).2.2.1.1⟩, i₁.range⟩
  · rw [f1, f3]
    have dis (y) (hy : y ∈ W.firsts) : l.seeds.Disjoint y.2.2.seeds := fun c m => (un c m).2.2.1 y hy
    exact List.forall_mem_cons.2 ⟨⟨nd, fun c m => (un c m).1, List.forall_mem_cons.2 ⟨fun n => (n rfl).elim, fun y hy _ => dis y hy⟩⟩, fun y hy =>
      ⟨(i.seeds y hy).1, (i.seeds y hy).2.1, List.forall_mem_cons.2 ⟨fun _ => (dis y hy).symm, (i.seeds y hy).2.2⟩⟩⟩
  · obtain w | ⟨y, hy, w⟩ := i₁.shown c m
    exacts [.inl (f5 ▸ w), .inr ⟨y, f1 ▸ List.mem_cons_of_mem _ hy, f2 ▸ w⟩]
  · rw [f1]
    refine List.forall_mem_cons.2 ⟨⟨a', by rw [ha']; simpa using get_set ha ha, by simp [q.2], fun j m => ?_⟩, i₁.named⟩
    obtain ⟨A, q1, -, q3, q4⟩ := (all j).1 m
    exact ⟨A, by simp only [q.1, ownAfter, show a.transcript.past.length = 0 by omega, if_true]; exact q1, q3.told (stb.pt here m), q4.told (stb.pt here m)⟩
  · rw [f1, f2]; intro e' l' w
    obtain ⟨⟨y, hy, u⟩, u'⟩ := i₁.dith e' l' w
    exact ⟨⟨y, List.mem_cons_of_mem _ hy, u⟩, u'⟩
  · rw [f1]; rintro o e' ⟨y, hy, j, m, p1, d, b1, w⟩
    rcases List.mem_cons.1 hy with rfl | hy'
    swap; · exact i₁.owned o e' ⟨y, hy', j, m, p1, d, b1, w⟩
    obtain ⟨A, -, -, q3, q4⟩ := (all j).1 m
    rw [stb.pt here m] at w; rw [fz] at p1
    rcases d with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d1, d2] at w
    exacts [q3.has p1 w, q4.has p1 w]
  · rw [f1, f5]
    exact List.forall_mem_cons.2 ⟨fun _ c m => (un c m).2.1, i₁.quiet⟩
  · rw [f1]
    refine List.forall_mem_cons.2 ⟨fun j m pl a b f d => ?_, i₁.lates⟩
    rw [fz] at pl
    obtain ⟨A, -, -, q3, q4⟩ := (all j).1 m
    obtain ⟨⟨c', pc⟩, -⟩ := (sc.range j m).2.2 pl
    obtain ⟨o, w⟩ : ∃ o, pt s l j a b .online f = some o := ⟨_, by simp only [pt, ptOf, pc, if_true]; rfl⟩
    have got {A} (q : Arcs s z.fallen l j a b A t.1) : ∃ v, Has t.1 o f v := by
      obtain ⟨v, v', -, h1, h2⟩ := q .online
      cases f; exacts [⟨v, h1.1 o w (.inl pl)⟩, ⟨v', h2.1 o w (.inl pl)⟩]
    obtain ⟨v, u⟩ : ∃ v, Has t.1 o f v := by
      rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [got q3, got q4]
    exact ⟨o, v, by rw [stb.pt here m]; exact w, u⟩
  · rw [f1, f3, f4]; intro w m
    obtain ⟨h1, h2, h3, h4, y, hy, h5⟩ := i₁.wides w m
    exact ⟨h1, h2, List.forall_mem_cons.2 ⟨fun u => (un _ u).2.2.2 w m rfl, h3⟩, h4, y, List.mem_cons_of_mem _ hy, h5⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Place
