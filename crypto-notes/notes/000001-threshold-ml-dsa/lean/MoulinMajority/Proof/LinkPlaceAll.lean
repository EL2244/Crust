import MoulinMajority.Proof.LinkPlaceReply
noncomputable section
namespace MoulinMajority.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {s s' : HiddenStore G} {l : Link G} {e : ℕ} {r : Broadcast G}
  {p : Private G} {W : Watch G} {z : GameState G} {j a b : Party G}

def Local (k : Kit G) (g : Fixed) (x : Vault G) (q : Low G β) : Prop :=
  ∀ s', ∃ ν : PMF (β × HiddenStore G), ∀ z T H, rr k g x q (z, s', T) H = avg ν fun y => H (y.1, z, y.2, T)
theorem Local.pure (v : β) : Local k g x (Pure.pure v) := fun s' => ⟨.pure (v, s'), fun _ _ _ => by rw [rr_pure, avg_pure]⟩
theorem Local.safely (y : SecretCall G) : Local k g x (MoulinMajority.safely y) := fun s' => ⟨fixed (gc g) (s'.answer k y), fun z T _ => rr_safely k g x y (z, s', T) _⟩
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
theorem Arcs.told {A s₁} (h : Arcs s l j a b A s₁) (q : pt s₁ l j = pt s l j) : Told s₁ l j a b A := fun u f o ne w => by
  obtain ⟨v, v', e, h1, h2⟩ := h u
  rw [q] at w; rw [e]
  cases f
  · have := h1.1 o w (.inr ne); rwa [half_both.1 this.2]
  · have := h2.1 o w (.inr ne); rwa [half_both.2 this.2]
theorem mask_eq {K D L I A} {t : Tri G} (sc : Scene s K D L e I l) (m : j ∈ others l) (d : Dir l j a b) (pl : Placed l j)
    (c : Core K (Owns s L) (fun x => Pts s L x ∨ D x) D t) (h : Arcs s l j a b A t.1) {T} (hT : T ∈ t.2.2.support) :
    mask l j a b (tab T I a b) = A := by
  obtain ⟨⟨c₁, pc⟩, rc⟩ := (sc.range j m).2.2 pl
  have val {u f v} (q : Got s l j a b u f v t.1) : v = if (pt s l j a b u f).isSome then halfOf f (tab T I a b u) else 0 := by
    cases w : pt s l j a b u f with
    | none => exact q.2 pl w
    | some o =>
      obtain ⟨v', e', hv⟩ := c.held o (I, a, b, u, f) _ ⟨_, sc.mem, j, m, pl, d, rfl, w⟩ (q.1 o w (.inl pl)).1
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
theorem Core.rekey {K K' O U D} {t : Tri G} (c : Core K O U D t) (h : ∀ J, J ∈ K ↔ J ∈ K') : Core K' O U D t :=
  ⟨c.same, c.look, c.held, fun T m J => (c.keys T m J).trans (h J), c.free, c.used, c.good⟩
theorem goal_first (ok : G.Ok) (h : l.runBelow = .inl e) (n1 : l.n = 1) : Goal k g (.step l r p) := fun W z s s' μ lg i c F F' h0 hF => by
  by_cases fine : W.Places z s (.step l r p) .quiet ∧ W.Steps z (.step l r p)
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fine
  obtain ⟨pl, st⟩ := fine
  obtain ⟨rid, new, nd, sub, dis, fr⟩ := (pl e h).1 n1
  simp only [Watch.Steps, h, Sum.elim_inl] at st
  obtain ⟨a, ha, -, seat, tt, tok, len, hear, -⟩ := st
  set I := ridOf l.task r with hI
  have nt (v) : (W.note z s (.step l r p) v).firsts = (e, I, l) :: W.firsts ∧ (W.note z s (.step l r p) v).seconds = W.seconds ∧
      (W.note z s (.step l r p) v).seeded = W.seeded := by simp [Watch.note, h, n1, hI]
  have P : Pairs s ((e, I, l) :: W.firsts) := by
    refine ⟨List.forall_mem_cons.2 ⟨⟨rfl, tok, rid, seat ▸ tt ▸ i.seated a (List.mem_of_getElem? ha)⟩, i.pairs.1⟩, fun y hy y' hy' => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨fun q => (List.mem_cons.1 hy').elim Eq.symm fun m => (new y' m q.symm).elim, fun j m => (fr j m).2.2.2.2 y' hy'⟩
    rcases List.mem_cons.1 hy' with rfl | hy'
    · exact ⟨fun q => (new y hy q).elim, fun j m j' m' q => Cond.symm ((fr j' m').2.2.2.2 y (List.mem_cons_of_mem _ hy) j m q.symm)⟩
    · exact i.pairs.2 y hy y' hy'
  have here : (e, I, l) ∈ (e, I, l) :: W.firsts := List.mem_cons_self
  have dl : ∀ q, Diths W.seconds q → q.2.2.1 = label "dither" := by rintro _ ⟨_, _, -, _, _, -, _, -, rfl⟩; rfl
  have sc : Scene s (I :: W.firsts.map (·.2.1)) (Diths W.seconds) ((e, I, l) :: W.firsts) e I l := by
    refine ⟨ok, P, here, List.mem_cons_self, dl, fun j m => ⟨(fr j m).1, (fr j m).2.1, (fr j m).2.2.2.1⟩, fun j m a b u f o d w sh => ?_⟩
    obtain ⟨ne, rn, -⟩ := pt_two w sh.1
    obtain ⟨y, hy, ⟨j', m', q⟩ | ⟨q, -⟩⟩ := i.shown _ sh.2
    swap; · exact ((fr j m).2.2.1 _ ((i.seeds y hy).2.1 q) rn).elim
    rcases P.run here (List.mem_cons_of_mem _ hy) m m' rn q with ⟨rfl, -⟩ | ⟨p1, p2, b1, b2, b3⟩
    · exact (new _ hy rfl).elim
    have d' : Dir y.2.2 j' a b := by simpa only [Dir, b2, b3, or_comm] using d
    rw [P.ent_inj here (List.mem_cons_of_mem _ hy) m m' d d' p1 p2 b1] at w
    obtain ⟨_, -, -, nm⟩ := i.named y hy
    obtain ⟨A, -, t1, t2⟩ := nm j' m'
    rcases d' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨p1, by rw [(t1 u f o ne w).1]; rfl⟩, ⟨p1, by rw [(t2 u f o ne w).1]; rfl⟩]
  let law (T : Tabs G) := if T.lookup I = none then (unif (Table G)).map fun a => (I, a) :: T else PMF.pure T
  have c₀ : Core (I :: W.firsts.map (·.2.1)) (Owns s W.firsts) (fun x => Pts s W.firsts x ∨ Diths W.seconds x) (Diths W.seconds) (s, s', μ.bind law) := by
    by_cases q : I ∈ W.firsts.map (·.2.1)
    · rw [show μ.bind law = μ from (bind_congr_on fun T m => if_neg fun w => by simpa [w] using (c.keys T m I).2 q).trans (PMF.bind_pure μ)]
      exact c.rekey fun J => ⟨List.mem_cons_of_mem _, fun w => (List.mem_cons.1 w).elim (· ▸ q) id⟩
    · rw [show μ.bind law = grown μ I from bind_congr_on fun T m => if_pos (Option.not_isSome_iff_eq_none.1 fun w => q ((c.keys T m I).1 w))]
      exact Core.grown c q fun o e' ⟨y, hy, _, _, _, _, b1, _⟩ b2 => (q (b2 ▸ b1 ▸ List.mem_map_of_mem hy)).elim
  have c₁ := c₀.mono (O' := Owns s ((e, I, l) :: W.firsts)) (U' := fun x => Pts s ((e, I, l) :: W.firsts) x ∨ Diths W.seconds x)
    (fun _ _ ⟨y, hy, q⟩ => ⟨y, List.mem_cons_of_mem _ hy, q⟩) (fun o e' ⟨y, hy, j, m, p1, d, b1, w⟩ => by
      rcases List.mem_cons.1 hy with rfl | hy'
      swap; · exact .inl ⟨y, hy', j, m, p1, d, b1, w⟩
      refine (Option.eq_none_or_eq_some _).symm.imp_left fun ⟨v, q⟩ => ?_
      rcases c.used o (by rw [q]; rfl) with ⟨y', hy', j', m', a', b', u', f', d', w'⟩ | q
      · obtain ⟨q, -, p2⟩ := P.pt_inj ok here (List.mem_cons_of_mem _ hy') m m' d d' (.inl p1) w w'
        simp only [Prod.mk.injEq] at q
        obtain ⟨q1, q2, q3, q4, q5⟩ := q
        exact ⟨y', hy', j', m', p2, q2 ▸ q3 ▸ d', b1.trans q1, by rw [q2, q3, q4, q5]; exact w'⟩
      · exact ((pt_facts w).2.1 (dl o q)).elim)
    (fun _ => Or.imp_left fun ⟨y, hy, q⟩ => ⟨y, List.mem_cons_of_mem _ hy, q⟩) fun _ q => q
  have loop := sim_loop (k := k) (g := g) (x := .step l r p) sc (fun j => decide (j ∈ G.corrupt ∨ j ∈ l.apart)) (fun j => by
    simp only [Placed, decide_eq_true_eq]; tauto) (others l) (fun _ m => m) (Grow.refl s)
  show rl (β := Response G) k g (Vault.answer false (.step l r p)) (z, s, lg) F ≤
    avg μ fun T => rr (β := Response G) k g (.step l r p) (Vault.answer true (.step l r p)) (z, s', T) F'
  simp only [step_eq h, n1, show ¬ (1 = 2) by decide, show ¬ (1 = 23) by decide, false_and, true_and, false_or, true_or, decide_true,
    List.filter_true, LawfulMonad.pure_bind, if_false, not_true, Bool.false_eq_true, not_false_eq_true, rr_reply, avg_pure, fixed_pure,
    rl_bind, rr_bind, rl_reply]
  obtain ⟨ν, hν⟩ := local_arcs (k := k) (g := g) (x := .step l r p) (l := l) ((others l).filter fun j => decide (j ∈ G.corrupt ∨ j ∈ l.apart)) s'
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
  have i₁ := i.pass (W' := W) rfl rfl kz (ps ▸ List.prefix_rfl) (ns ▸ List.prefix_rfl) g₂.2 (by rw [g₂.1]; exact i.counted)
    (fun _ => .inl) (List.Subset.refl _) fun c m => .inl (by rwa [g₂.1] at m)
  have stb : Stable s t.1 ((e, I, l) :: W.firsts) := .of_eq ps ns
  obtain ⟨f1, f2, f3⟩ := nt v.1
  refine hF v.1 v.2 t lg₁ ?_ (by unfold CoreAt; rw [f1, f2, stb.owns, stb.pts]; exact c₂)
  refine ⟨i₁.seated, i₁.counted, f3 ▸ i₁.seeded, f1 ▸ stb.pairs P, ?_, ?_, fun c m => ?_, ?_, ?_⟩
  · rw [f1, f3]
    exact List.forall_mem_cons.2 ⟨fun j m => ⟨ps ▸ (fr j m).1, ns ▸ (fr j m).2.1, (stb _ here j m).2 ▸ (fr j m).2.2.1⟩, i₁.range⟩
  · rw [f1, f3]
    exact List.forall_mem_cons.2 ⟨⟨nd, sub, List.forall_mem_cons.2 ⟨fun n => (n rfl).elim, fun y hy _ => dis y hy⟩⟩, fun y hy =>
      ⟨(i.seeds y hy).1, (i.seeds y hy).2.1, List.forall_mem_cons.2 ⟨fun _ => (dis y hy).symm, (i.seeds y hy).2.2⟩⟩⟩
  · obtain ⟨y, hy, w⟩ := i₁.shown c m
    exact ⟨y, f1 ▸ List.mem_cons_of_mem _ hy, f2 ▸ w⟩
  · rw [f1]
    refine List.forall_mem_cons.2 ⟨⟨a', by rw [ha']; simpa using get_set ha ha, by simp [q.2], fun j m => ?_⟩, i₁.named⟩
    obtain ⟨A, q1, -, q3, q4⟩ := (all j).1 m
    exact ⟨A, by simp only [q.1, ownAfter, show a.transcript.past.length = 0 by omega, if_true]; exact q1, q3.told (stb.pt here m), q4.told (stb.pt here m)⟩
  · rw [f1, f2]; intro e' l' w
    obtain ⟨⟨y, hy, u⟩, u'⟩ := i₁.dith e' l' w
    exact ⟨⟨y, List.mem_cons_of_mem _ hy, u⟩, u'⟩
end MoulinMajority.Linking.Place
namespace MoulinMajority.Linking
open MoulinMajority.Linking.Place
theorem placing : Placing := placing_of fun G k ok g x => by
  cases x with
  | ora z => exact goal_after (y := .ora z) id (fun _ => (id_map _).symm) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | count =>
    exact goal_bare (y := .move .look) nofun (·.2) (fun _ => rfl)
      (fun z => leaves_mono (move_look z) fun _ q => .of_eq (by rw [q])) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | look => exact goal_after (y := .look) (·.2) (fun _ => rfl) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | start j t => exact goal_bare (y := .move (.start j t)) nofun id (fun _ => (id_map _).symm) (move_start j t) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | sign c ts msg => exact goal_after (y := .sign c ts msg) id (fun _ => (id_map _).symm) fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | step l r p =>
    cases h : l.runBelow with
    | inr e => exact goal_next h
    | inl e =>
      by_cases n1 : l.n = 1
      · exact goal_first ok.1 h n1
      by_cases n2 : l.n = 2
      exacts [goal_second h n2, goal_later h n1 n2]
  | abort l => exact goal_stop l
  | audit l b => exact goal_audit l b
  | sec y free => exact goal_sec y free
end MoulinMajority.Linking
