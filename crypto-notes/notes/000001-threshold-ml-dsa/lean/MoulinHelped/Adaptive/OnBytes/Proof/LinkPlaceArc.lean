-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceArc`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceStep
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
open scoped ENNReal
variable {G : Setup} {β γ ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {s : HiddenStore G} {l : Link G} {j a b : Party G}
  {F₀ : Finset (Party G)} {K : List (SessionId G)} {D S : Place → Prop} {L : List (First G)} {e : ℕ} {I : SessionId G}
  {P : Place → Ent G → Prop} {R : Place → Place → Prop} {Pu Qu : Place → Prop}

def one (l : Link G) (o i j : Party G) (u : Use) (h : Bool) : Low G Drawn :=
  if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h)
  else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u h)) else pure 0
def both (x y : Drawn) : Fin (2 ^ 21) → Twin := fun n => ((x n : Moulin.Fp), (y n : Fq))
def arcWith (f : Use → Bool → Low G Drawn) : Low G PairStreams := do
  let v ← uses.mapM fun u => both <$> f u false <*> f u true
  pure fun u => v.getD (uses.idxOf u) 0
theorem arc_eq (o i j : Party G) : l.streamsFor o i j = arcWith (one l o i j) := rfl
theorem arcWith_pure : ∃ A, arcWith (fun _ _ => pure 0) = (pure A : Low G PairStreams) :=
  ⟨_, by simp only [arcWith, map_pure, seq_pure, List.mapM_pure, LawfulMonad.pure_bind]; rfl⟩
structure Scene (R : Place → Place → Prop) (s : HiddenStore G) (F₀ : Finset (Party G)) (K : List (SessionId G)) (D S : Place → Prop) (L : List (First G))
    (P : Place → Ent G → Prop) (e : ℕ) (I : SessionId G) (l : Link G) : Prop where
  ok : G.Ok
  pairs : Pairs F₀ s L
  mem : (e, I, l) ∈ L
  key : I ∈ K
  dith : ∀ p, D p → Side p.2.2.1
  range : ∀ j ∈ others l, l.keys j < s.pairs.length ∧ (j ∈ l.task.partners l.party → l.runs j < s.names.length) ∧
    (Placed F₀ l j → (∃ c, pairOf s l j = some (.inl c)) ∧ (j ∈ l.task.partners l.party → ∃ c, runOf s l j = some (.inl c)))
  hid : ∀ j ∈ others l, ∀ a b u h p, Dir l j a b → pt s l j a b u h = some p → Shown s p → (Placed F₀ l j → (s.fixed.lookup p).isSome) ∧ (p.1 = 2 → Placed F₀ l j)
  apart : ∀ p e', P p e' → e'.1 ≠ I ∧ ∀ j a b u h, pt s l j a b u h ≠ some p
  unsealed : ∀ p q, R p q → ∀ j a b u h, pt s l j a b u h ≠ some p
def Mid (R : Place → Place → Prop) (s : HiddenStore G) (F₀ : Finset (Party G)) (K : List (SessionId G)) (D S : Place → Prop) (L : List (First G))
    (P : Place → Ent G → Prop) (Pu Qu : Place → Prop) (s₀ : HiddenStore G) (t : Tri G) : Prop :=
  Core R F₀ K (Owners F₀ s L P) (fun x => ((Pts s L x ∨ S x) ∨ Pu x) ∨ Qu x) D t ∧ Grow s₀ t.1
def Got (s : HiddenStore G) (F₀ : Finset (Party G)) (l : Link G) (j a b : Party G) (u : Use) (h : Bool) (v : Drawn) (s₁ : HiddenStore G) : Prop :=
  (∀ p, pt s l j a b u h = some p → Placed F₀ l j ∨ u ≠ .online → Has s₁ p h v) ∧ (Placed F₀ l j → pt s l j a b u h = none → v = 0)
theorem Got.grow {u h v s₁ s₂} (q : Got s F₀ l j a b u h v s₁) (w : Grow s₁ s₂) : Got s F₀ l j a b u h v s₂ :=
  ⟨fun p e c => (q.1 p e c).grow w, q.2⟩
theorem sim_same {y : SecretCall G} (n : ¬ y matches .disclose .. | .fall ..) {t : Tri G} {Q : y.Reply → y.Reply → Tri G → Prop} (q : Sh y.Reply)
    (e : t.1.answer k y = (·, t.1) <$> q) (e' : t.2.1.answer k y = (·, t.2.1) <$> q) (h : ∀ v, Q v v t) :
    Sim k g x (safely y) (safely y) (· = t) Q := .atom fun t' w F F' hF => by
  subst w
  simp only [plain_eq _ n, e, e', fixed_map, avg_map]
  rw [avg_comm]; exact avg_mono _ fun v => hF v v t' (h v)
theorem sim_one (sc : Scene R s F₀ K D S L P e I l) (m : j ∈ others l) (d : Dir l j a b) (u h) {s₀} (gr : Grow s s₀) :
    Sim k g x (one l j a b u h) (if Placed F₀ l j then pure 0 else one l j a b u h) (Mid R s F₀ K D S L P Pu Qu s₀)
      fun v v' t => Mid R s F₀ K D S L P Pu Qu s₀ t ∧ (¬ Placed F₀ l j → v = v') ∧ Got s F₀ l j a b u h v t.1 := Sim.of fun t ⟨c, gt⟩ => by
  have g1 := gr.trans gt
  have ps : t.1.pairs = s.pairs := by rw [g1.1]
  have ns : t.1.names = s.names := by rw [g1.1]
  have sh {p} (w : Shown t.1 p) : Shown s p := by rw [g1.1] at w; exact w
  have ps' : t.2.1.pairs = s.pairs := by rw [c.same, ps]
  have ns' : t.2.1.names = s.names := by rw [c.same, ns]
  obtain ⟨r1, r2, r3⟩ := sc.range j m
  have zero (q : pt s l j a b u h = none) : Sim k g x (pure (0 : Drawn)) (if Placed F₀ l j then pure (0 : Drawn) else pure 0) (· = t)
      fun v v' t => Mid R s F₀ K D S L P Pu Qu s₀ t ∧ (¬ Placed F₀ l j → v = v') ∧ Got s F₀ l j a b u h v t.1 := by
    rw [ite_self]; exact Sim.pure fun _ w => w ▸ ⟨⟨c, gt⟩, fun _ => rfl, fun p e => by simp [q] at e, fun _ _ => rfl⟩
  have hidden {p} (hp : pt s l j a b u h = some p) (F : Drawn × HiddenStore G → ℝ≥0∞) (F' : Drawn × HiddenStore G → Tabs G → ℝ≥0∞)
      (hF : ∀ v v' t₁, Mid R s F₀ K D S L P Pu Qu s₀ t₁ ∧ (¬ Placed F₀ l j → v = v') ∧ Got s F₀ l j a b u h v t₁.1 → F (v, t₁.1) ≤ avg t₁.2.2 (F' (v', t₁.2.1))) :
      (Placed F₀ l j → avg (fixed (gc g) (t.1.draws p h)) F ≤ avg t.2.2 (F' (0, t.2.1))) ∧
      (¬ Placed F₀ l j → avg (fixed (gc g) (t.1.draws p h)) F ≤ avg t.2.2 fun T => avg (fixed (gc g) (t.2.1.draws p h)) (F' · T)) := by
    have us : ((Pts s L p ∨ S p) ∨ Pu p) ∨ Qu p := .inl (.inl (.inl ⟨_, sc.mem, j, m, a, b, u, h, d, hp⟩))
    refine ⟨fun pl => draws_left (e := (I, a, b, u, h)) c (.inl ⟨_, sc.mem, j, m, pl, d, rfl, hp⟩) sc.key (d.elim (fun q => q.1 ▸ q.2 ▸ ⟨pl.2.2, pl.2.1⟩) fun q => q.1 ▸ q.2 ▸ ⟨pl.2.1, pl.2.2⟩) ?_ ?_ us (pt_facts hp).1 (fun n w => ?_) F (fun s' => F' (0, s'))
      fun v t₁ c₁ g₁ has => hF v 0 t₁ ⟨⟨c₁, gt.trans g₁⟩, (· pl |>.elim), fun p' e _ => by rw [hp] at e; cases e; exact has,
        fun _ e => by simp [hp] at e⟩, fun pl => draws_both c ?_ (fun q w => sc.unsealed _ q w _ _ _ _ _ hp) us (pt_facts hp).1 (pt_facts hp).2.1 F F' fun v t₁ c₁ g₁ has =>
        hF v v t₁ ⟨⟨c₁, gt.trans g₁⟩, fun _ => rfl, fun p' e w => ?_, (pl · |>.elim)⟩⟩
    · rintro q (⟨y, hy, j', m', pl', d', eI, hq⟩ | o)
      swap; · exact ((sc.apart _ _ o).1 rfl).elim
      exact Option.some.inj (hq.symm.trans ((sc.pairs.ent_inj sc.mem hy m m' d d' pl pl' eI.symm).symm.trans hp))
    · rintro e' (⟨y, hy, j', m', pl', d', eI, hq⟩ | o)
      swap; · exact ((sc.apart _ _ o).2 _ _ _ _ _ hp).elim
      rw [(sc.pairs.pt_inj sc.ok sc.mem hy m m' d d' (.inl pl) hp hq).1, ← eI]
    · obtain ⟨y, w⟩ := Option.isSome_iff_exists.1 ((sc.hid j m a b u h p d hp (sh w)).1 pl)
      rw [g1.2 _ _ w] at n; cases n
    · rintro (⟨e', ⟨y, hy, j', m', pl', d', -, hq⟩ | o⟩ | q)
      exacts [pl (sc.pairs.pt_inj sc.ok sc.mem hy m m' d d' (.inr pl') hp hq).2.1, (sc.apart _ _ o).2 _ _ _ _ _ hp, (pt_facts hp).2.1 (sc.dith p q)]
    · rw [hp] at e; cases e
      rcases pt_cases hp with ⟨n, -⟩ | ⟨-, c', w', -, -, rfl⟩
      exacts [(w.elim pl (· n)).elim, has rfl fun q => pl ((sc.hid j m a b u h _ d hp (sh q)).2 rfl)]
  unfold one
  by_cases late : u = .online
  · simp only [if_pos late]
    have po : pairOf s l j = some s.pairs[l.keys j] := List.getElem?_eq_getElem r1
    cases w : s.pairs[l.keys j] with
    | inl c' =>
      rw [w] at po
      have hp : pt s l j a b u h = some (1, c', label "pad", encode ([l.sid, l.task.part a, l.task.part b] ++ [le 8 (modulus h)])) := by
        simp [pt, ptOf, late, po]
      split_ifs with pl
      · exact Sim.unsample (.lone fun t' q F F' hF => by
          subst q; simpa only [plain, HiddenStore.answer, ps, getD_of po, Sum.elim_inl, avg_pure] using (hidden hp F F' hF).1 pl)
      · exact .atom fun t' q F F' hF => by
          subst q; simpa only [plain, HiddenStore.answer, ps, ps', getD_of po, Sum.elim_inl] using (hidden hp F F' hF).2 pl
    | inr c' =>
      rw [w] at po
      have pl : ¬ Placed F₀ l j := fun pl => by obtain ⟨⟨c, q⟩, -⟩ := r3 pl; rw [po] at q; cases q
      rw [if_neg pl]
      refine sim_same (by simp) ((fun u i => u.draw (modulus h) i) <$> t.1.prfAt 1 (.inr c') "pad" ([l.sid, l.task.part a, l.task.part b] ++ [le 8 (modulus h)])) ?_ ?_ fun v =>
        ⟨⟨c, gt⟩, fun _ => rfl, fun p e => by simp [pt, ptOf, late, po] at e, (pl · |>.elim)⟩
      · simp only [HiddenStore.answer, ps, getD_of po, Sum.elim_inr, HiddenStore.drawn, Functor.map_map]
      · simp only [HiddenStore.answer, ps', getD_of po, Sum.elim_inr, HiddenStore.drawn, Functor.map_map, HiddenStore.prfAt, c.ask]
  simp only [if_neg late]
  by_cases pa : j ∈ l.task.partners l.party
  swap; · simp only [if_neg pa]; exact zero (by simp [pt, ptOf, late, runOf, pa])
  simp only [if_pos pa]
  have r4 := r2 pa
  have sp : (l.streamId a b u h).2.1 = h := rfl
  have ro : s.names[l.runs j]? = some s.names[l.runs j] := List.getElem?_eq_getElem (r2 pa)
  have rn : runOf s l j = s.names[l.runs j]? := if_pos pa
  cases i : (l.streamId a b u h).input with
  | none =>
    have q : pt s l j a b u h = none := by simp [pt, ptOf, late, i]
    split_ifs with pl
    · exact Sim.unsample (.lone fun t' w F F' hF => by
        subst w; simp only [plain, HiddenStore.answer, i, Option.elim, fixed_pure, avg_pure]
        exact hF 0 0 t' ⟨⟨c, gt⟩, fun _ => rfl, fun p e => by simp [q] at e, fun _ _ => rfl⟩)
    · exact sim_same (by simp) (pure 0) (by simp only [HiddenStore.answer, i, Option.elim]; rfl) (by simp only [HiddenStore.answer, i, Option.elim]; rfl)
        fun v => ⟨⟨c, gt⟩, fun _ => rfl, fun p e => by simp [q] at e, (pl · |>.elim)⟩
  | some w =>
    cases v : s.names[l.runs j] with
    | inl c' =>
      rw [v] at ro
      have hp : pt s l j a b u h = some (2, c', label w.1, encode w.2) := by simp [pt, ptOf, late, rn, ro, i]
      split_ifs with pl
      · exact Sim.unsample (.lone fun t' q F F' hF => by
          subst q; simpa only [plain, HiddenStore.answer, ns, getD_of ro, i, sp, Option.elim, Sum.elim_inl, avg_pure] using (hidden hp F F' hF).1 pl)
      · exact .atom fun t' q F F' hF => by
          subst q; simpa only [plain, HiddenStore.answer, ns, ns', getD_of ro, i, sp, Option.elim, Sum.elim_inl] using (hidden hp F F' hF).2 pl
    | inr c' =>
      rw [v] at ro
      have pl : ¬ Placed F₀ l j := fun pl => by obtain ⟨c, q⟩ := (r3 pl).2 pa; rw [rn, ro] at q; cases q
      rw [if_neg pl]
      refine sim_same (by simp) ((fun u i => u.draw (modulus h) i) <$> t.1.gAt (.inr c') w.1 w.2) ?_ ?_ fun v =>
        ⟨⟨c, gt⟩, fun _ => rfl, fun p e => by simp [pt, ptOf, late, rn, ro] at e, (pl · |>.elim)⟩
      · simp only [HiddenStore.answer, ns, getD_of ro, i, Option.elim, Sum.elim_inr, HiddenStore.drawn, Functor.map_map]; rfl
      · simp only [HiddenStore.answer, ns', getD_of ro, i, Option.elim, Sum.elim_inr, HiddenStore.drawn, Functor.map_map, HiddenStore.gAt, c.ask]; rfl
def Arcs (s : HiddenStore G) (F₀ : Finset (Party G)) (l : Link G) (j a b : Party G) (A : PairStreams) (s₁ : HiddenStore G) : Prop :=
  ∀ u, ∃ v w, A u = both v w ∧ Got s F₀ l j a b u false v s₁ ∧ Got s F₀ l j a b u true w s₁
theorem Arcs.grow {A s₁ s₂} (q : Arcs s F₀ l j a b A s₁) (w : Grow s₁ s₂) : Arcs s F₀ l j a b A s₂ :=
  fun u => let ⟨v, v', e, h, h'⟩ := q u; ⟨v, v', e, h.grow w, h'.grow w⟩
theorem at_idx [BEq ι] [LawfulBEq ι] [_root_.Zero γ] (d : List (ι × β)) (f : ι × β → γ) {u : ι} (m : u ∈ d.map (·.1)) :
    ∃ y ∈ d, y.1 = u ∧ (d.map f).getD ((d.map (·.1)).idxOf u) 0 = f y := by
  have lt := List.idxOf_lt_length_iff.2 m
  have lt' : (d.map (·.1)).idxOf u < d.length := by simpa using lt
  refine ⟨d[(d.map (·.1)).idxOf u], List.getElem_mem _, ?_, getD_of (by simp [lt'])⟩
  exact (List.getElem_map Prod.fst).symm.trans (List.getElem_idxOf lt)
theorem sim_arc (sc : Scene R s F₀ K D S L P e I l) (m : j ∈ others l) (d : Dir l j a b) {s₀} (gr : Grow s s₀) :
    Sim k g x (l.streamsFor j a b) (arcWith fun u h => if Placed F₀ l j then pure 0 else one l j a b u h) (Mid R s F₀ K D S L P Pu Qu s₀)
      fun A A' t => Mid R s F₀ K D S L P Pu Qu s₀ t ∧ (¬ Placed F₀ l j → A = A') ∧ Arcs s F₀ l j a b A t.1 := by
  rw [arc_eq]
  refine ((Sim.mapM uses (fun done t => Mid R s F₀ K D S L P Pu Qu s₀ t ∧ ∀ y ∈ done, (¬ Placed F₀ l j → y.2.1 = y.2.2) ∧
    ∃ v w, y.2.1 = both v w ∧ Got s F₀ l j a b y.1 false v t.1 ∧ Got s F₀ l j a b y.1 true w t.1) fun done u _ _ => Sim.of fun t p => ?a).mono
    (fun t p => ⟨p, by simp⟩) fun _ _ _ h => h).bind fun r r' => Sim.pure ?b
  case a =>
    obtain ⟨⟨c, gt⟩, old⟩ := p
    simp only [seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine ((sim_one (Pu := Pu) (Qu := Qu) sc m d u false (gr.trans gt)).mono (fun t' (q : t' = t) => by subst q; exact ⟨c, .refl _⟩) fun _ _ _ h => h).bind fun v v' =>
      Sim.of fun t₁ ⟨⟨c₁, g₁⟩, e₁, q₁⟩ => ((sim_one (Pu := Pu) (Qu := Qu) sc m d u true ((gr.trans gt).trans g₁)).mono (fun t' (q : t' = t₁) => by subst q; exact ⟨c₁, .refl _⟩)
      fun _ _ _ h => h).bind fun w w' => Sim.pure fun t₂ ⟨⟨c₂, g₂⟩, e₂, q₂⟩ => ⟨⟨c₂, (gt.trans g₁).trans g₂⟩, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨h1, v, w, h2, h3, h4⟩ := old y hy
      exact ⟨h1, v, w, h2, h3.grow (g₁.trans g₂), h4.grow (g₁.trans g₂)⟩
    · rw [List.mem_singleton.1 hy]
      exact ⟨fun n => by rw [e₁ n, e₂ n], v, w, rfl, q₁.grow g₂, q₂⟩
  case b =>
    rintro t ⟨d, e, rfl, rfl, c, h⟩
    refine ⟨c, fun n => by rw [List.map_congr_left fun y hy => (h y hy).1 n], fun u => ?_⟩
    obtain ⟨y, hy, rfl, q⟩ := at_idx d (·.2.1) (u := u) (by rw [e]; simp [uses])
    rw [← e]; simp only [q]; exact (h y hy).2
theorem sim_loop (sc : Scene R s F₀ K D S L P e I l) (q : Party G → Bool) (hq : ∀ j ∈ others l, q j ↔ ¬ Placed F₀ l j) (M : List (Party G)) :
    (∀ j ∈ M, j ∈ others l) → ∀ {s₀}, Grow s s₀ → Sim k g x (M.mapM (pairArcs l)) ((M.filter q).mapM (pairArcs l)) (Mid R s F₀ K D S L P Pu Qu s₀)
      fun r r' t => Mid R s F₀ K D S L P Pu Qu s₀ t ∧ ∀ j, (j ∈ M → ∃ A, r.lookup j = some A ∧ r'.lookup j = (if Placed F₀ l j then none else some A) ∧
        Arcs s F₀ l j l.party j A.1 t.1 ∧ Arcs s F₀ l j j l.party A.2 t.1) ∧ (j ∉ M → r.lookup j = none ∧ r'.lookup j = none) := by
  induction M with
  | nil => exact fun _ _ _ => Sim.pure fun t c => ⟨c, fun j => ⟨nofun, fun _ => ⟨rfl, rfl⟩⟩⟩
  | cons j M ih =>
    intro sub s₀ gr
    have m := sub j (by simp)
    have two := (sim_arc (k := k) (g := g) (x := x) (Pu := Pu) (Qu := Qu) sc m (.inl ⟨rfl, rfl⟩) gr).bind
      (f := fun A => l.streamsFor j j l.party >>= fun B => pure (j, A, B))
      (f' := fun A => (arcWith fun u h => if Placed F₀ l j then pure 0 else one l j j l.party u h) >>= fun B => pure (j, A, B))
      (Q' := fun y y' t => Mid R s F₀ K D S L P Pu Qu s₀ t ∧ y.1 = j ∧ (¬ Placed F₀ l j → y = y') ∧ Arcs s F₀ l j l.party j y.2.1 t.1 ∧ Arcs s F₀ l j j l.party y.2.2 t.1)
      fun A A' => Sim.of fun t₁ ⟨⟨c₁, g₁⟩, e₁, q₁⟩ => ((sim_arc (Pu := Pu) (Qu := Qu) sc m (.inr ⟨rfl, rfl⟩) (gr.trans g₁)).mono
        (fun t' (q : t' = t₁) => by subst q; exact ⟨c₁, .refl _⟩) fun _ _ _ h => h).bind fun B B' => Sim.pure fun t₂ ⟨⟨c₂, g₂⟩, e₂, q₂⟩ =>
        ⟨⟨c₂, g₁.trans g₂⟩, rfl, fun n => by rw [e₁ n, e₂ n], q₁.grow g₂, q₂⟩
    have pa : pairArcs l j = l.streamsFor j l.party j >>= fun A => l.streamsFor j j l.party >>= fun B => pure (j, A, B) := by
      simp only [pairArcs, seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    have rest (y : Party G × PairStreams × PairStreams) (f : List (Party G × PairStreams × PairStreams) → List (Party G × PairStreams × PairStreams))
        (hf : ∀ r', f r' = if Placed F₀ l j then r' else y :: r') : Sim k g x (M.mapM (pairArcs l) >>= fun r => pure (y :: r))
        ((M.filter q).mapM (pairArcs l) >>= fun r => pure (f r))
        (fun t => Mid R s F₀ K D S L P Pu Qu s₀ t ∧ y.1 = j ∧ Arcs s F₀ l j l.party j y.2.1 t.1 ∧ Arcs s F₀ l j j l.party y.2.2 t.1) fun r r' t =>
        Mid R s F₀ K D S L P Pu Qu s₀ t ∧ ∀ i, (i ∈ j :: M → ∃ A, r.lookup i = some A ∧ r'.lookup i = (if Placed F₀ l i then none else some A) ∧
          Arcs s F₀ l i l.party i A.1 t.1 ∧ Arcs s F₀ l i i l.party A.2 t.1) ∧ (i ∉ j :: M → r.lookup i = none ∧ r'.lookup i = none) :=
      Sim.of fun t₁ ⟨⟨c₁, g₁⟩, e₁, q₁, q₁'⟩ => ((ih (fun i h => sub i (by simp [h])) (gr.trans g₁)).mono
        (fun t' (q : t' = t₁) => by subst q; exact ⟨c₁, .refl _⟩) fun _ _ _ h => h).bind fun r r' => Sim.pure fun t₂ ⟨⟨c₂, g₂⟩, h⟩ => by
        obtain ⟨j, A⟩ := y; obtain rfl := e₁
        refine ⟨⟨c₂, g₁.trans g₂⟩, fun i => ?_⟩
        by_cases n : i = j
        · subst n
          refine ⟨fun _ => ⟨A, by simp, ?_, q₁.grow g₂, q₁'.grow g₂⟩, fun n => (n (by simp)).elim⟩
          rw [hf]; split_ifs with pl
          · by_cases o : i ∈ M
            · obtain ⟨_, -, w, -⟩ := (h i).1 o; rw [w, if_pos pl]
            · exact ((h i).2 o).2
          · simp
        · have n' : (i == j) = false := by simpa using n
          have : (f r').lookup i = r'.lookup i := by rw [hf]; split_ifs <;> simp [List.lookup_cons, n']
          simpa only [List.mem_cons, n, false_or, List.lookup_cons, n', this] using h i
    rw [List.mapM_cons, List.filter_cons]
    by_cases pl : Placed F₀ l j
    · obtain ⟨A₀, e₀⟩ := arcWith_pure (G := G)
      simp only [if_pos pl, e₀, LawfulMonad.pure_bind] at two
      rw [if_neg (by simpa [hq j m] using pl), pa, ← bind_pure ((M.filter q).mapM _)]
      simpa only [LawfulMonad.pure_bind] using two.bind (f' := fun _ => (M.filter q).mapM (pairArcs l) >>= fun r => pure r)
        fun y y' => (rest y id fun _ => (if_pos pl).symm).mono (fun t h => ⟨h.1, h.2.1, h.2.2.2⟩) fun _ _ _ h => h
    · simp only [if_neg pl] at two
      rw [if_pos ((hq j m).2 pl), List.mapM_cons, pa]
      exact two.bind fun y y' => Sim.of fun t h => by
        rw [← h.2.2.1 pl]
        exact (rest y (y :: ·) fun _ => (if_neg pl).symm).mono (fun t' (q : t' = t) => q ▸ ⟨h.1, h.2.1, h.2.2.2⟩) fun _ _ _ h => h
end MoulinHelped.Adaptive.OnBytes.Linking.Place
