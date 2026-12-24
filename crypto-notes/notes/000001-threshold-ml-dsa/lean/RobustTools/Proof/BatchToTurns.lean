import RobustTools.Proof.BatchToTurnsStep
import RobustTools.Proof.BatchFromTools
/-! Under strict tallies and locks no act comes out of turn before a clash, and without this mark the world is the layer. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra Strict
open scoped ENNReal
namespace Turns
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}
  {m : E.Mem} {s : Hy E} {R : G.Real} {a : Aux G} {T T₀ : Tape G} {tb : Tb₁ E} {i : G.H} {n : ℕ}

theorem Turn.reveal (f : Fine E X M) {h} (k : Turn X M m h R a T) (κ ρ) : Turn X M { m with tally := (m.tally.reveal κ i ρ).2 } h R a T := by
  unfold Committing.State.reveal
  split
  · rename_i e
    split_ifs
    exacts [k.books f (k.book.again e rfl .inr) rfl rfl, k]
  · exact k
theorem Turn.give (f : Fine E X M) {h} (k : Turn X M m h R a T) (κ) : Turn X M { m with tally := (m.tally.give κ i).2 } h R a T := by
  unfold Committing.State.give
  split
  · rename_i e
    split_ifs
    exacts [k.books f (k.book.again e rfl .inl) rfl rfl, k]
  · exact k

theorem step_good (f : Fine E X M) (c : E.Call) {st : RS G × Tb₁ E} (good : Good X M m s st.1) :
    ∀ r ∈ (lawWith (below X M) (acts₄ X M c (m, s)) st).support, Good X M r.1.2.1 r.1.2.2 r.2.1 := by
  intro r hr
  obtain ⟨⟨⟨R, T₀⟩, a⟩, tb⟩ := st
  rcases good with b | ⟨odd, T, k, g⟩
  · exact .inl (lawWith_leaves (front_flag c b) _ r hr)
  have stay : Good X M m s ((R, T₀), a) := .inr ⟨odd, T, k, g⟩
  have run {i n} {p : Course G → Prog (Ask₁ E) (Ans₁ E) (E.Answer × E.Mem × Hy E)} {r}
      (hr : r ∈ (lawWith (below X M) ((m.runs i n).elim (pure (Answer.refused, m, s)) p) (((R, T₀), a), tb)).support)
      (hp : ∀ u, m.runs i n = some u → r ∈ (lawWith (below X M) (p u) (((R, T₀), a), tb)).support → Good X M r.1.2.1 r.1.2.2 r.2.1) :
      Good X M r.1.2.1 r.1.2.2 r.2.1 := by
    rcases e : m.runs i n with _ | u <;> rw [e] at hr
    · obtain rfl := mem_lawWith_pure.1 hr; exact stay
    · exact hp u e hr
  rcases c with (z | z) | ask
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨y₁, y₂, y₃⟩ := mem_hashes (call z) (by rwa [via_call])
    exact .inr ⟨odd, T, by rw [y₁, y₂]; exact k, g.trans (lift_grows y₃ :)⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [show y.2.1 = _ from mem_hash₁ _ _ y hy]
    exact stay
  cases ask with
  | start i x priv => exact start_good f k g odd hr
  | list i n l => exact list_good f k g odd hr
  | reply i n e => exact reply_good f k g odd hr
  | fix k₁ k₂ =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    refine (Classical.em y.1.flag).imp_right fun ok => ?_
    obtain ⟨y₁, y₂, y₃, y₄, v₁, v₂, v₃⟩ := fix_next k.link g hy ok
    refine ⟨fun q => odd (y₁ q), _, ⟨y₂, k.book, v₁ ▸ k.why.tight, fun rid v b q => ?_, by rw [v₁, v₂, v₃]; exact k.why.world,
      by rw [v₂, v₃]; exact k.why.shown⟩, .refl _⟩
    obtain ⟨x, P, ne, all, z⟩ := k.why.verdict rid v b (v₁ ▸ q)
    refine ⟨x, P, ne, all, fun w al => ?_⟩
    obtain ⟨l, hl⟩ := al.1
    obtain ⟨n, L, e, -⟩ := AllIn.run (s := y.2.1.1) al hl
    obtain ⟨_, -, -, -, -, -, kn⟩ := k.link.sane.run (y₃ ▸ e : living (R.runs l n) = some L)
    dsimp only at al ⊢
    rw [y₄ kn] at al ⊢
    exact z (v₂ ▸ w) al
  | draw i =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    refine (Classical.em y.1.2.flag).imp_right fun ok => ?_
    have x := draw_next k.link g hy ok
    exact ⟨fun q => odd (x.odd q), _, ⟨x.link, k.book, k.why.move f k.link.sane x.link.sane x.back .refl (fun _ _ => id) x.verdict x.world x.shown⟩,
      .refl _⟩
  | result i n =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [show y.2.1 = _ from (mem_pure_up rfl hy).2]
    exact stay
  | root i n ρ =>
    refine run hr fun u e hr => ?_
    split_ifs at hr <;> obtain rfl := mem_lawWith_pure.1 hr
    exacts [.inr ⟨odd, T, k.reveal f _ _, g⟩, stay]
  | pads i n q =>
    refine run hr fun u e hr => ?_
    split_ifs at hr <;> obtain rfl := mem_lawWith_pure.1 hr <;> exact stay
  | entry i n =>
    refine run hr fun u e hr => ?_
    split_ifs at hr <;> obtain rfl := mem_lawWith_pure.1 hr
    exacts [.inr ⟨odd, T, k.give f _, g⟩, stay]
  | «open» i n =>
    refine run hr fun u e hr => ?_
    split_ifs at hr with p
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact open_good f k g odd e p hy
    · obtain rfl := mem_lawWith_pure.1 hr; exact stay
  | ready i n pre =>
    refine run hr fun u e hr => ?_
    split_ifs at hr with p
    swap
    · obtain rfl := mem_lawWith_pure.1 hr; exact stay
    obtain ⟨⟨⟨o, m₂⟩, st, tb'⟩, hz, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z₁, v, z₂, z₃, z₄⟩ := mem_latch (x := .test (u.view.rid, true) u.req.prog.preparers u.notes pre)
      (P := fun r : Prop × E.locks.State => r.2 = m.locks ∧ (r.1 → ∀ l ∈ u.req.prog.preparers, ∀ y,
      m.locks.noted (u.view.rid, true) l = some (y, u.notes l) → m.locks.locked (u.view.rid, true) l))
      (by exact leaves_map _ _ fun _ => ⟨rfl, fun z => z.2 trivial⟩) hz
    dsimp only at z₁ z₂ z₃ z₄ hr
    subst z₁ z₂ z₃
    split_ifs at hr with q
    swap
    · obtain rfl := mem_lawWith_pure.1 hr; exact stay
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    refine (Classical.em y.1.flag).imp_right fun ok => ?_
    obtain ⟨locked, w, v⟩ := ready_turn f k e p (z₄ q)
    have x := finish_next f k.link g e p hy ok w v
    have fl := k.book.filed e
    exact ⟨fun q => odd (x.odd q), _, k.next f e (u' := { u with phase := .ready }) (.phase (fun _ => ⟨⟨nofun, nofun⟩, nofun⟩) (fun _ => .inr rfl) (by rw [p]; nofun))
      ⟨fun _ => fl.shut (.inr (.inl p)), fun _ => fl.joined (by rw [p]; exact ⟨nofun, nofun⟩), fun _ => fl.locked (.inl p), fun _ => locked,
        fl.noted⟩ x, .refl _⟩

theorem good_first (t : G.Table) : Good X M (.start : E.Mem) (hyFirst E) ((realFirst t, Tape.first), .start) :=
  .inr ⟨id, _, ⟨⟨sane_first t, rfl, rfl, fun _ => ⟨False.elim, fun h => h rfl⟩, rfl, nofun, nofun, fun _ _ _ => ⟨rfl, rfl⟩,
    fun _ h => absurd rfl h, nofun⟩, ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩,
    ⟨nofun, nofun, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩⟩, .refl _⟩

/-! ## The layer -/

abbrev Low₁ (E : Extra G) : Plus G ⊕ E.Hash → Type := Two Plus.Ans fun _ => G.Dg
def up₂ (c : Plus G) : Prog (Plus G ⊕ E.Hash) (Low₁ E) c.Ans := call (R := Low₁ E) (.inl c)
def pass : (c : Plus G ⊕ E.Hash) → Unit → Prog (Ask₁ E) (Ans₁ E) (Low₁ E c × Unit)
  | .inl c, u => (·, u) <$> up₁ c
  | .inr z, u => (·, u) <$> hash₁ z
/-- Each verdict stands under the name of its view. -/
def Keyed (h : E.Sim) : Prop := ∀ rid v ok, h.verdict rid = some (v, ok) → v.rid = rid
def Same (t : Lay E) (_ : Unit) (s : Hy E) : Prop := t = (s.sim, s.flag) ∧ Keyed s.sim
theorem pass_up (c : Plus G) (u) : (up₂ (E := E) c).serve pass u = (·, u) <$> up₁ c := serve_call ..
/-- A program of the layer against one that also gives a mark. -/
abbrev Marks₂ {α : Type} (p : Prog (Plus G ⊕ E.Hash) (Low₁ E) (α × E.Sim)) (q : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)) : Prop :=
  Par (fun a b => a.1.1 = b.1 ∧ a.1.2 = b.2.1 ∧ Keyed b.2.1) (p.serve pass ()) q
theorem par_refl {α : Type} (p : Prog (Ask₁ E) (Ans₁ E) α) : Par (fun a b => a = b) p p := (Par.leaves (Ends.triv p)).mono fun _ _ h => h.1
theorem par_done {α : Type} {p q} (h : Marks₂ (α := α) p q) (s : Hy E) :
    Both₂ pass Same (p >>= fun r => (r.1, ·) <$> fresh up₂ (r.2, s.flag)) () (doneH up₁ s q) := by
  unfold Both₂ doneH
  rw [serve_seq]
  exact h.bind fun a b ⟨e₁, e₂, k⟩ => .ask _ fun _ => .ask _ fun _ => .ret ⟨e₁, by rw [e₂], k⟩
theorem pass_keep (h : E.Sim) (o P) : (keep up₂ i h o P).serve pass () = (·, ()) <$> keep (up₁ (E := E)) i h o P := by
  rcases o with _ | ⟨v, _ | m⟩
  · rfl
  · rfl
  · simp only [keep, serve_map]
    split_ifs
    · rw [grow_pure (fun z => up₂ (.hash z)), grow_pure (fun z => up₁ (.hash z)), serve_map,
        serve_passes fun z u => pass_up (.hash z) u]
      simp only [Functor.map_map]
    · rfl
theorem keyed_keep {h : E.Sim} (k : Keyed h) (o P) : Leaves Keyed (keep (up₁ (E := E)) i h o P) := by
  rcases o with _ | ⟨v, _ | m⟩
  exacts [k, k, ends_any _ fun _ => k]
theorem par_keep {α : Type} {h : E.Sim} (k : Keyed h) (o) (x : α) (P) (b : Prop) :
    Marks₂ ((x, ·) <$> keep up₂ i h o P) ((x, ·, b) <$> keep up₁ i h o P) := by
  unfold Marks₂
  rw [serve_map, pass_keep, Functor.map_map]
  exact (Par.leaves (keyed_keep k _ _)).map fun a b e => ⟨rfl, e.1, e.1 ▸ e.2⟩
theorem par_spoils {h : E.Sim} (k : Keyed h) (y rid T) : Par (fun a b => a.1 = b.1 ∧ Keyed b.1)
    ((spoilsL X M up₂ y rid T h).serve pass ()) (spoilsH X M (up₁ (E := E)) drawn y rid T h) := by
  unfold spoilsL spoilsH
  dsimp only
  rw [serve_ite]
  refine .ite (fun _ => .pure ⟨rfl, k⟩) fun _ => .ask _ fun o => ?_
  rcases o with _ | ⟨rest, car, priv⟩
  · exact .ret ⟨rfl, k⟩
  · exact .draw _ fun _ => .ret ⟨rfl, k⟩
theorem par_closes {h : E.Sim} (k : Keyed h) (u) : Marks₂ (closesL X M up₂ i u h) (closesH X M up₁ drawn i u h) := by
  unfold closesL closesH Marks₂
  rw [serve_ite]
  refine .ite (fun _ => .pure ⟨rfl, rfl, k⟩) fun _ => .ask _ fun o => ?_
  rcases o with _ | T
  · exact .ret ⟨rfl, rfl, k⟩
  refine .ask _ fun (ok : Prop) => ?_
  have k' : Keyed { h with verdict := update h.verdict u.view.rid (some (u.view, ok)) } := fun rid v b q => by
    by_cases d : rid = u.view.rid
    · simp only [d, update_self, Option.some.injEq, Prod.mk.injEq] at q
      rw [d, q.1]
    · exact k rid v b (by simpa only [update_of_ne d] using q)
  show Par _ (Prog.serve pass (ite _ _ _) ()) (ite _ _ _)
  rw [serve_ite]
  refine .ite (fun _ => .pure ⟨rfl, rfl, k'⟩) fun _ => ?_
  rw [serve_map]
  exact (par_spoils k' ..).map fun a b e => ⟨by rw [e.1]; rfl, e.1, e.2⟩
theorem unveils_eq {h : E.Sim} (k : Keyed h) (u : Course G) : unveils X m u h = unveilsH X (fun κ => m.tally.sum κ (u.view.rid, true)) u h :=
  congrArg (fun p => (h.shown u.view.rid).elim (given (unif E.tallies.Blinds) p) .pure) (funext fun _ => propext
    (forall₂_congr fun v ok => forall₂_congr fun _ _ => imp_congr_right fun q => by rw [k _ _ _ q]))

theorem alike : Alike₂ (E := E) pass Same (layer X M (up₂ (E := E))) ((hyb X M up₁ drawn).core X) := by
  have code {α β : Type} {h : E.Sim} (k : Keyed h) (p : Prog G.Hash (Setting.Hash.Ans G) (α × G.Live)) (φ : α → β) (i n) (b : Prop) :
      Marks₂ ((fun o => (φ o.1, { h with runs := put h.runs i n (some o.2) })) <$> p.via fun z => up₂ (.hash z))
        ((fun o => (φ o.1, { h with runs := put h.runs i n (some o.2) }, b)) <$> p.via fun z => up₁ (.hash z)) := by
    unfold Marks₂
    rw [serve_map, serve_passes fun z u => pass_up (.hash z) u, Functor.map_map]
    exact (par_refl _).map fun _ _ e => ⟨by rw [e], by rw [e], k⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i n _ _ _ => pass_up _ _, ?_, ?_⟩
  · rintro k₁ k₂ _ ⟨⟩ s ⟨rfl, k⟩
    exact .ask _ fun _ => .ask _ fun _ => .ask _ fun _ => .ret ⟨rfl, k⟩
  · rintro i _ ⟨⟩ s ⟨rfl, k⟩; exact par_done (.ask _ fun _ => .ret ⟨rfl, rfl, k⟩) s
  · rintro i x y _ ⟨⟩ s ⟨rfl, k⟩; exact par_done (.ask _ fun _ => .ret ⟨rfl, rfl, k⟩) s
  · rintro i n _ ⟨⟩ s ⟨rfl, k⟩
    refine par_done ?_ s
    dsimp only
    rcases s.sim.runs i n with _ | L
    · rcases s.sim.base.runs i n with _ | c | c | _ <;> try exact .pure ⟨rfl, rfl, k⟩
      unfold Marks₂; dsimp only; rw [serve_ite]
      exact .ite (fun _ => .pure ⟨rfl, rfl, k⟩) fun _ => .ask _ fun _ => par_keep k ..
    · exact code k _ (fun o : Option G.Msg => o.getD 0) i n _
  · rintro i n e _ ⟨⟩ s ⟨rfl, k⟩
    refine par_done ?_ s
    dsimp only
    rcases s.sim.runs i n with _ | L
    · rcases s.sim.base.runs i n with _ | c | c | _ <;> try exact .pure ⟨rfl, rfl, k⟩
      unfold Marks₂; dsimp only; rw [serve_ite]
      exact .ite (fun _ => .pure ⟨rfl, rfl, k⟩) fun _ => .ask _ fun _ => par_keep k ..
    · exact code k _ id i n _
  · rintro m i n b u _ ⟨⟩ s ⟨rfl, k⟩
    unfold Both₂
    refine (serve_seq ..).symm ▸ Par.bind (par_done ?_ s) fun a b e => ?_
    · unfold Marks₂
      rw [serve_ite, apply_ite (Functor.map _)]
      refine .ite (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, k⟩
      rw [← id_map (Prog.serve ..)]
      exact (par_closes k u).map fun _ _ e => e
    · exact .draw _ fun _ => .ret ⟨by rw [e.1], e.2⟩
  · rintro i n _ ⟨⟩ s ⟨rfl, k⟩
    refine (serve_map ..).symm ▸ Par.map (par_done ?_ s) fun a b e => e.2
    dsimp only
    rcases s.sim.base.runs i n with _ | c | c | _ <;> try exact .pure ⟨rfl, rfl, k⟩
    unfold Marks₂; dsimp only; rw [serve_ite]
    exact .ite (fun _ => .ask _ fun _ => .ret ⟨rfl, rfl, k⟩) fun _ => .pure ⟨rfl, rfl, k⟩
  · rintro m i n u _ ⟨⟩ s ⟨rfl, k⟩
    refine par_done (.ask _ fun (o : Option G.Track) => ?_) s
    show Par _ (Prog.serve pass (o.elim (pure s.sim) (fun T => spoilsL X M up₂ u.req u.view.rid T s.sim) >>= _) ())
      (o.elim (pure (s.sim, s.sim.world u.view.rid = none)) (fun T => spoilsH X M up₁ drawn u.req u.view.rid T s.sim) >>= _)
    rw [serve_seq]
    refine Par.bind (Rel := fun a b => a.1 = b.1 ∧ Keyed b.1) ?_ fun a b e => ?_
    · cases o
      exacts [.pure ⟨rfl, k⟩, par_spoils (M := M) k ..]
    · rw [e.1, unveils_eq e.2]
      exact .draw _ fun _ => .ret ⟨rfl, rfl, e.2⟩
  · rintro i r g u _ ⟨⟩ s ⟨rfl, -⟩; rfl

theorem mean_pass {α : Type} (p : Prog (Plus G ⊕ E.Hash) (Low₁ E) α) (st : RS G) (φ : α → ℝ≥0∞) :
    mean (lawWith (below X M) (p.serve pass ()) (st, fun _ => none)) (fun r => φ r.1.1) =
      mean (lawWith (plusReal E.entry X M) (aside (fun _ : E.Hash => unif G.Dg) p) st) fun r => φ r.1 := by
  rw [aside, mean_lawWith_map, mean_lawWith_serve _ _ _ _ _ fun r => φ r.1.1, mean_lawWith_serve _ _ _ _ _ fun r => φ r.1.1,
    ← lawWith_abs (fun u : Unit × RS G × Tb₁ E => (u.2.2, u.2.1)) ?_ p ((), st, fun _ => none), mean_map]
  rintro (c | z) ⟨⟨⟩, st, t⟩
  · refine ext_mean fun g => ?_
    simp only [under, Common.keeps, pass, up₁, below, Lock.beside, peeked, mean_map, mean_lawWith_map, lawWith_call]
  · refine ext_mean fun g => ?_
    cases e : t z with
    | some v => simp only [under, Common.keeps, pass, hash₁, below, Lock.beside, mean_map, mean_lawWith_map, lawWith_call, e, ro_some _ e, mean_pure,
        mean_lawWith_pure]
    | none => simp only [under, Common.keeps, pass, hash₁, below, Lock.beside, mean_map, mean_lawWith_map, lawWith_call, e, ro_none _ e,
        mean_lawWith_sample]
end Turns
open Turns

theorem hopTurns : HopTurns := fun G _ E X M f α A g _ => by
  beta_reduce
  rw [world₄, worth₁, runReal, mean_bind]
  refine mean_mono _ fun t _ => ?_
  have inv := lawWith_inv (h := hostOf X M ((hyb X M up₁ drawn).core X) True) (Inv := fun s => Good X M s.1.1 s.1.2 s.2.1)
    (fun c s k r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact step_good f c k y hy) A (s := ((.start, hyFirst E), ((realFirst t, Tape.first), .start), fun _ => none)) (good_first t)
  refine (mean_mono _ fun r hr => (?_ : _ ≤ if r.2.1.2.flag then 1 else g r.1)).trans (le_of_eq ?_)
  · by_cases b : r.2.1.2.flag
    · rw [if_pos b, if_pos (.inl b)]
    · rw [if_neg b, if_neg fun z => z.elim b ((inv r hr).resolve_left b).1]
  rw [layered, ← mean_pass _ _ fun r : α × Prop => if r.2 then 1 else g r.1, serve_map, mean_lawWith_map, hostOf]
  refine (mean_lawWith_serve _ _ A _ _ fun r : (α × E.Mem × Hy E) × RS G × Tb₁ E => if r.1.2.2.flag then 1 else g r.1.1).symm.trans ?_
  refine (Par.mean_eq (Par.serve (fun x => par_front (fun z => pass_up (.hash z)) (fun _ _ => serve_call ..) alike True x) A
    (t := (.start, simFirst E, False)) (s := ()) (t' := (.start, hyFirst E)) ⟨rfl, rfl, nofun⟩) _ (fun a b s e => ?_) _).symm
  simp only [e.1, e.2.2.1]

end RobustTools.Proof.Batch
