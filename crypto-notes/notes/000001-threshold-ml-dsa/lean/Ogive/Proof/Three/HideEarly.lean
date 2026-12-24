import Ogive.Proof.Three.HideEarlyAsk
import Ogive.Proof.Three.HideAnswersSpares
/-! # Three signers on the box of terms: calls of oracles, Deal, the toss and Commit -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {G : Tb Γ} {β β' : Books Γ} {e e' : Extra Γ} {s s' : St Γ} {a : Rho × Mat} {x₀ : Option Pair}
namespace Early
/-- What a step must give. -/
abbrev Post (G : Tb Γ) (a : Rho × Mat) {α : Type} (y : Both Γ α) (s' : St Γ) : Prop := ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a)

/-! ## Calls of oracles -/
theorem tame_known {x : Keyed Γ} (k : x.Known) : Tame (atF x) := by cases x <;> first | exact k | trivial
theorem only_ora {z : Ora .three Γ} (n : ∀ pid b K i sd, z ≠ pt (.commit pid b K i sd)) : Only MayPub z.answer := by
  rcases z with y | x | x
  · exact only_fips ⟨trivial, nofun⟩
  · exact only_H ⟨by cases x <;> trivial, n⟩
  · exact only_ite (fun k => only_map _ (only_F ⟨tame_known k, nofun⟩)) fun _ => trivial
theorem reads_nil {z : Ora .three Γ} (n : ∀ pid b K i sd, z ≠ pt (.commit pid b K i sd)) (y : z.Reply) : Front.reads z y = [] := by
  unfold Front.reads; split
  exacts [(n _ _ _ _ _ rfl).elim, rfl]
theorem ora (f : e.Fine) (t : Tidy late β e) (v : Inv G β e s a) (z : Ora .three Γ) : Run G ((step late a x₀ (.ora z) β e).via tr) s (Post G a) := by
  simp only [step, Common.via_map]
  by_cases c : ∃ pid b K i sd, z = pt (.commit pid b K i sd)
  · obtain ⟨pid, b, K, i, sd, rfl⟩ := c
    rw [via_open]
    refine run_map ((commit_asked v (blocks_of t.blocks) pid b K i sd).mono ?_)
    rintro _ s' - - ⟨rfl, -, w⟩
    exact ⟨f.1, fun _ => w⟩
  · have n pid b K i sd : z ≠ pt (.commit pid b K i sd) := fun x => c ⟨_, _, _, _, _, x⟩
    refine run_map ((run_open v.guard (blocks_of t.blocks) (only_ora n)).mono fun y s' _ _ k => ⟨f.1, fun _ => ?_⟩)
    dsimp only
    rw [reads_nil n]
    exact v.mild k.2.1 k.2.2.1

/-! ## Deal -/
theorem deal (f : e.Fine) (t : Tidy late β e) (v : Inv G β e s a) (rest) (p : Pre β e (.deal rest)) : Run G ((step late a x₀ (.deal rest) β e).via tr) s (Post G a) := by
  have none (y l) : β.lists y ≠ some l := fun m => by
    obtain ⟨P, m, -⟩ := t.lists.lists y.1 y.2 l m
    have := (t.blocks.pools _ P m).2.1
    rw [show β.key = none from p] at this; cases this
  exact run_pure fun _ _ => ⟨f.1, fun _ => ⟨v.guard.more .of_eq, fun h m => More.filed (β := β) (e := e) .of_eq (v.filed h m), v.blocks.congr,
    fun y l _ m => (none y l m).elim, fun y l _ _ _ m => (none y l m).elim, v.lists.pbs, v.lists.gave, v.lists.lbs, v.lists.masked⟩⟩

/-! ## The toss -/
theorem wired_pools (vf : ∀ h ∈ s.made, Filed β e h) (vb : WiredBlocks G β e s) (vl : WiredLists G β e s a) (t : Tidy late β e) (g : Guard G β' e s) (m : More β e β' e) (h₂ : β'.opens = β.opens) (h₃ : β'.sent = β.sent)
    (h₄ : β'.asked = β.asked) (h₅ : β'.key = β.key) (h₆ : β'.lists = β.lists) (h₇ : β'.stages = β.stages) (h₈ : β'.gave = β.gave) (h₉ : β'.sealed = β.sealed) :
    Inv G β' e s a := by
  have old {pid P} (x : β'.pools pid = some P) (y : ∃ P₀ ∈ β.pools pid, True) : β.pools pid = some P := by
    obtain ⟨P₀, y, -⟩ := y
    rw [m.pools _ _ y] at x; cases x; exact y
  have b : WiredBlocks G { β with pools := β'.pools } e s := ⟨vb.sent,
    fun i pid b o P x y => vb.opens i pid b o P x (old y (((blocks_of t.blocks).opens i pid b o x).imp fun _ k => ⟨k.1, trivial⟩)),
    vb.unlocked, vb.reads, vb.read,
    fun pid b K w P cm sum x y z => vb.plan pid b K w P cm sum x (old y ((t.blocks.plan pid b K w x).2.imp fun _ k => ⟨k.1, trivial⟩)) z⟩
  have l : WiredLists G { β with pools := β'.pools } e s a := ⟨vl.lists, vl.digs, vl.pbs, vl.gave, vl.lbs, fun i d c y l P x₁ x₂ x₃ x₄ => by
    obtain ⟨p, q⟩ := at_iff.1 x₃
    obtain ⟨P₀, r, -⟩ := t.lists.lists i d l p
    obtain ⟨Q, u⟩ := seat_of r i
    have : β'.seat i l.pid = some Q := seat_ext m.pools u
    obtain rfl : P = Q := Option.some.inj (q.symm.trans this)
    exact vl.masked i d c y l P x₁ x₂ (at_iff.2 ⟨p, u⟩) x₄⟩
  exact ⟨g, fun h x => m.filed (vf h x), b.congr rfl h₂ h₃ h₄, l.congr rfl h₅ h₆ h₇ h₈ h₉⟩
theorem mem_drawnAt {pid S J} {h : Hd Γ} (m : h ∈ drawnAt pid S J) : ∃ g j, ¬ Hidden S g ∧ (h = .coins pid (S.group g) j ∨ h = .noise pid (S.group g) j) := by
  simp only [drawnAt, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at m
  obtain ⟨j, -, g, ⟨-, k⟩, m⟩ := m
  exact ⟨g, j, k, m⟩
theorem toss (f : e.Fine) (t : Tidy late β e) (v : Inv G β e s a) (pid S J named) (p : Pre β e (.toss pid S J named)) :
    Run G ((step late a x₀ (.toss pid S J named) β e).via tr) s (Post G a) := by
  simp only [step, Common.via_map]
  rw [via_sec (.toss pid S J), tr]
  have new : β.pools pid = none := p.2.1
  let β₁ : Books Γ := { β with
    pools := update β.pools pid (some ⟨S, 0, G.pub (.toss pid), J, 0, 0, 0, named⟩), base := update β.base pid β.tosses, tosses := β.tosses + J }
  have more : More β e β₁ e := by
    constructor <;> try dsimp only [β₁]
    exacts [Ext.update new _, .rfl, .rfl, .rfl, fun _ => id, .rfl, .rfl]
  have op : Open β₁ e (.toss pid) := by simp [Open, β₁]
  refine run_map (run_bind (run_light v.guard (fun h m => ?_) (ordered_of fun h m => ?_)) fun _ s₁ _ _ ⟨g₁, k₁, n₁⟩ =>
    run_bind (run_opens (β' := β₁) (e' := e) g₁.core (fun h m => .inr ?_) (ordered_of fun h m => ?_) (lean_named g₁.lean fun h m => ?_) more.open
      more.seen fun h m => ?_) fun _ s₂ _ _ ⟨c₂, n₂⟩ => ?_)
  · simp only [groupKeys, List.mem_cons, List.mem_map] at m
    rcases m with rfl | ⟨_, -, rfl⟩
    exacts [⟨good_toss _, trivial, trivial⟩, ⟨good_key .., trivial, trivial⟩]
  · simp only [groupKeys, List.mem_cons, List.mem_map] at m
    rcases m with rfl | ⟨_, -, rfl⟩ <;> nofun
  · obtain ⟨g, j, k, rfl | rfl⟩ := mem_drawnAt m
    exacts [⟨not_not.1 k, False.elim, fun _ _ _ x _ => price_coins x new⟩, ⟨not_not.1 k, False.elim, fun _ _ _ x _ => price_noise x new⟩]
  · have (g : Fin 3) : ∀ d ∈ [Hd.key (S.group g) pid, .toss pid], d ∈ s₁.made := List.forall_mem_cons.2
      ⟨(n₁.made _).2 (.inr (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, List.mem_finRange g, rfl⟩))),
        List.forall_mem_singleton.2 ((n₁.made _).2 (.inr (List.mem_cons_self ..)))⟩
    obtain ⟨g, j, -, rfl | rfl⟩ := mem_drawnAt m <;> exact this g
  · obtain ⟨g, j, -, rfl | rfl⟩ := mem_drawnAt m <;> trivial
  · obtain ⟨g, j, k, rfl | rfl⟩ := mem_drawnAt m <;> exact ⟨trivial, List.forall_mem_cons.2 ⟨not_not.1 k, List.forall_mem_singleton.2 op⟩⟩
  have k₂ : Mild s₁ s₂ := ⟨n₂.later, fun _ _ _ _ _ m => n₂.asked ▸ m, fun h m => ((n₂.made h).1 m).imp_right fun m => by
    obtain ⟨g, j, -, rfl | rfl⟩ := mem_drawnAt m <;> trivial, fun h m => (n₂.shut h).2 ⟨m, fun x => by
    obtain ⟨g, j, -, rfl | rfl⟩ := mem_drawnAt x <;> exact (g₁.shut _ m).2⟩⟩
  have g₂ : Guard G β₁ e s₂ := c₂.guard fun h m => (g₁.shut h ((n₂.shut h).1 m).1).2
  refine (run_fetch c₂ (n₂.later.made _ ((n₁.made _).2 (.inr (List.mem_cons_self ..)))) op).mono fun y s₃ _ _ ⟨x, c₃, k₃⟩ => ⟨f.1, fun _ => ?_⟩
  obtain rfl := x.trans (val_toss ..)
  have mild := k₁.trans (k₂.trans k₃.mild)
  exact wired_pools (filed_mild v.filed mild) (v.blocks.mild mild) (v.lists.later mild.later) t (g₂.still c₃ k₃) more rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## Commit -/
theorem no_plan (t : TidyBlocks β e) {i pid b K} (p : Pre β e (.commit i pid b K)) : e.plan (pid, b) = none := by
  obtain ⟨P, m, ⟨u, q, rfl⟩, -, -, n, -⟩ := p
  by_contra c
  obtain ⟨⟨K', w⟩, c⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨-, P', m', cm, sum, k⟩ := t.plan _ _ _ _ c
  obtain rfl : P = P' := Option.mem_unique m m'
  obtain ⟨o, x, -⟩ := k q u
  obtain ⟨y, -, z, -⟩ := t.opens _ _ _ _ x
  rw [sent_none t n] at z; cases z
theorem wired_entered {l : List (Hd Γ)} (w : WiredBlocks G β e s) (k : Entered s s' l) : WiredBlocks G β e s' where
  sent i pid a K x m := ⟨k.later.made _ (w.sent i pid a K x m).1, (w.sent i pid a K x m).2⟩
  opens i pid a o P m m' := ⟨(w.opens i pid a o P m m').1.later k.later, fun l => k.later.noted _ ((w.opens i pid a o P m m').2 l)⟩
  unlocked pid a K i m n := by
    by_cases c : Hd.cmt pid a K i ∈ s.made
    · exact w.unlocked pid a K i c fun x => n ((k.shut _).2 (.inl x))
    · exact (n ((k.shut _).2 (.inr ⟨((k.made _).1 m).resolve_left c, c, id⟩))).elim
  reads y m := (w.reads y m).later k.later
  read pid a K i sd m := w.read pid a K i sd (k.asked ▸ m)
  plan pid a K x P cm sum m m' m'' := by
    obtain ⟨pad, p, q⟩ := w.plan pid a K x P cm sum m m' m''
    exact ⟨pad, p, fun l => ⟨(q l).1, fun c sd y h => (q l).2 c sd y ⟨k.asked ▸ h.1, h.2⟩⟩⟩
theorem run_cmt (t : Tidy late β e) (v : Inv G β e s a) {i pid b K} (p : Pre β e (.commit i pid b K)) : Run G (tr (.cmt pid b K i)) s fun x s' =>
    x = vl G (.cmt pid b K i) ∧ Hd.cmt pid b K i ∈ s'.made ∧ Inv G β e s' a := by
  have n : ¬ ∃ w, e.plan (pid, b) = some (K, w) := by simp [no_plan t.blocks p]
  obtain ⟨P, m, sits, -⟩ := p
  have good : Good β e (.cmt pid b K i) := ⟨trivial, False.elim, fun _ _ _ x _ => price_cmt x (blocks_of t.blocks) n⟩
  refine run_bind (run_enter v.guard.core (by simp [good_tok, good_sd sits.1, good]) (by simp [Ordered, Hd.needs]) (lean_named v.guard.lean (by simp [Hd.Named])))
    fun _ s₁ _ _ ⟨c₁, k₁⟩ => ?_
  have mem : Hd.cmt pid b K i ∈ s₁.made := (k₁.made _).2 (by simp)
  have v₁ : Inv G β e s₁ a := ⟨v.guard.entered c₁ k₁ (List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_singleton.2 n⟩⟩),
    fun h x => ((k₁.made h).1 x).elim (v.filed h) (List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_singleton.2 ⟨P, m, sits⟩⟩⟩ h),
    wired_entered v.blocks k₁, v.lists.later k₁.later⟩
  exact (run_fetch c₁ mem trivial).mono fun _ _ _ _ ⟨x, c, k⟩ => ⟨x, k.made ▸ mem, v₁.mild (v₁.guard.still c k) k.mild⟩
theorem inv_next (v : Inv G β e s a) (n) : Inv G β { e with next := n } s a :=
  ⟨v.guard.more .of_eq, fun h m => More.filed (β := β) (e := e) .of_eq (v.filed h m), v.blocks.congr, v.lists.congr⟩
theorem inv_sent (v : Inv G β e s a) {i pid b K} (n : e.plan (pid, b) = none) (m : Hd.cmt pid b K i ∈ s.made) :
    Inv G { β with sent := update β.sent (i, pid, b) (some (K, vl G (.cmt pid b K i))) } e s a := by
  refine ⟨v.guard.more .of_eq, fun h m => More.filed (β := β) (e := e) .of_eq (v.filed h m),
    ⟨fun j p c L x y => ?_, v.blocks.opens, v.blocks.unlocked, v.blocks.reads, v.blocks.read, fun p c L w P cm sum x y z => ?_⟩, v.lists.congr⟩
  · rcases update_some y with ⟨u, u'⟩ | ⟨-, u⟩
    · cases u; cases u'; exact ⟨m, rfl⟩
    · exact v.blocks.sent j p c L x u
  · obtain ⟨pad, q, r⟩ := v.blocks.plan p c L w P cm sum x y z
    refine ⟨pad, q, fun l => ⟨fun u => ?_, (r l).2⟩⟩
    have : (P.S l, p, c) ≠ (i, pid, b) := fun k => by cases k; rw [n] at x; cases x
    dsimp only
    rw [update_of_ne this]
    exact (r l).1 u
theorem commit (f : e.Fine) (t : Tidy late β e) (v : Inv G β e s a) (i pid b K) (p : Pre β e (.commit i pid b K)) :
    Run G ((step late a x₀ (.commit i pid b K) β e).via tr) s (Post G a) := by
  simp only [step]
  cases hP : β.seat i pid with
  | none => exact run_pure fun _ _ => ⟨f.1, fun _ => v⟩
  | some P =>
    simp only [Option.elim_some, Proof.commit, drawnOf, flags, Bool.false_eq_true, if_false, false_and, Common.via_bind]
    refine run_bind ((via_sec (.cmt pid b K i)).symm ▸ run_cmt t v p) ?_
    rintro _ s₁ - - ⟨rfl, mem, v₁⟩
    cases padsOf K (vl G (.cmt pid b K i)).2 with
    | none => exact run_pure fun _ _ => ⟨f.1, fun _ => inv_next v₁ _⟩
    | some pad =>
      simp only [Option.elim_some, Common.via_bind, via_each, via_ite, Common.via_pure]
      refine run_bind (run_each (I := fun s => Inv G β e s a ∧ Hd.cmt pid b K i ∈ s.made) (P := fun _ _ => True) (fun x s i₀ =>
        (run_each (I := fun s => Inv G β e s a ∧ Hd.cmt pid b K i ∈ s.made) (P := fun _ _ => True) (fun g s i₁ => run_ite (fun _ => ?_)
          fun _ => run_pure fun _ _ => ⟨trivial, i₁⟩) i₀).mono fun _ _ _ _ k => ⟨trivial, k.2⟩) ⟨v₁, mem⟩) fun y s₂ _ _ ⟨_, v₂, m₂⟩ => run_pure fun _ _ => ?_
      · exact (run_run (A := a.2) i₁.1.guard (blocks_of t.blocks) (only_drawn ⟨trivial, fun _ => .inr trivial⟩ ⟨trivial, fun _ => .inr trivial⟩)).mono
          fun _ _ _ _ k => ⟨trivial, i₁.1.mild k.2.1 k.2.2, k.2.2.later.made _ i₁.2⟩
      · split_ifs
        exacts [⟨f.1, fun _ => inv_next v₂ _⟩, ⟨f.1, fun _ => inv_next (inv_sent v₂ (no_plan t.blocks p) m₂) _⟩]
end Early
theorem keeps_early : Keeps early := fun _ _ _ _ x _ _ _ c f t p _ v => by
  cases x <;> first | exact c.elim | skip
  exacts [Early.ora f t v _, Early.deal f t v _ p, Early.toss f t v _ _ _ _ p, Early.commit f t v _ _ _ _ p]
end Ogive.Three.Proof.Hide
