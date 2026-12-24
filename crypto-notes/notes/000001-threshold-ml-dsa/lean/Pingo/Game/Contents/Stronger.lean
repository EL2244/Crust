import Pingo.Statement.Contents
import Common.Threshold.Proof.Simulate
import Common.Tools.Same
import Common.Tools.Prog

/-! # Pingo: each win at level 4 is a win at complete contents -/
noncomputable section
namespace Pingo.Game.Contents
open Classical Finset Function
open Common Common.Threshold Pingo.Contents
variable {Γ : Family}

section General
variable {Q Q' α σ β : Type} {R : Q → Type} {R' : Q' → Type}
theorem below_leaves {I : α → Prop} {p : Common.Prog Q R α} {f f' : α → Common.Prog Q R Prop} (hp : Leaves I p)
    (e : ∀ a, I a → (f a).Below (f' a)) : (p >>= f).Below (p >>= f') := fun σ h s => by
  simp only [mean_lawWith_seq]
  exact mean_mono _ fun r hr => e r.1 (lawWith_leaves hp s r hr) σ h r.2
theorem leaves_served {P : α → Prop} (h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)) {p : Common.Prog Q R α} (hp : Leaves P p) (s : σ) :
    Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact (Leaves.of_forall (fun _ => trivial) _).bind fun r _ => ih r.1 (hp _) r.2
theorem leaves_via {P : α → Prop} (h : (x : Q) → Common.Prog Q' R' (R x)) {p : Common.Prog Q R α} (hp : Leaves P p) :
    Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact (Leaves.of_forall (fun _ => trivial) _).bind fun r _ => ih r (hp _)
theorem update_cases {_ : DecidableEq α} (f : α → σ) (i v j) : j = i ∧ update f i v j = v ∨ update f i v j = f j := by
  by_cases c : j = i
  · subst c; exact .inl ⟨rfl, update_self ..⟩
  · exact .inr (update_of_ne c ..)
/-- Without its record, a run is that of the plain host. -/
theorem serve_noting (h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)) (note : (x : Q) → R x → σ → Set β) (p : Common.Prog Q R α) (u) :
    (fun r => (r.1, r.2.1)) <$> p.serve (noting h note) u = p.serve h u.1 :=
  serve_abs Prod.fst (fun x s => by simp [noting]) p u
end General

/-- What a step does to the store and the approvals. -/
def Approves (s : State Γ) (n : ℕ) (t : Option (Command (types Γ))) (s' : State Γ) : Prop := s'.pub = s.pub ∧
  ∀ k r, s'.desk.approved k = some r → s.desk.approved k = some r ∨ k = n ∧ t = some (.sign ⟨holding s.pub, r.1, r.2, none⟩)
theorem Approves.same {s : State Γ} {n t} : Approves s n t s := ⟨rfl, fun _ _ => .inl⟩
theorem step_approves (s : State Γ) (i n x) : Leaves (fun a => Approves s n x.getLeft? a.2) (s.step i n x) := by
  unfold State.step
  split
  · next d e =>
    refine ⟨rfl, fun k r h => ?_⟩
    rcases x with (_ | _ | q | _ | (_ | L)) | y <;> simp only [Desk.step] at e
    case inl.sign =>
      split_ifs at e with c <;> cases e
      · by_cases kn : k = n
        · subst kn
          obtain ⟨sh, D, m, aux⟩ := q
          obtain ⟨rfl, rfl, -⟩ := c
          cases (update_self ..).symm.trans h
          exact .inr ⟨rfl, rfl⟩
        · exact .inl (by simpa [update_of_ne kn] using h)
      · exact .inl h
    case inl.other.some => split_ifs at e; cases e; exact .inl h
    case inr => rcases q : s.desk.pool n with _ | r <;> rw [q] at e <;> cases e; exact .inl h
    all_goals cases e; exact .inl h
  · exact Leaves.map _ (.of_forall (fun _ => ⟨rfl, fun _ _ => .inl⟩) _)

section Any
variable {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {plain : S.In → In Γ} {st : S.State → State Γ}
  {C : Finset (Party Γ)}
/-- The scheme keeps the store and the desk of `scheme`. -/
structure Keeps (S : Scheme (types Γ) O RO) (st : S.State → State Γ) : Prop where
  card : ∀ p i, S.card p i = i
  given : ∀ p h, S.given p h → h = holding p
  setup : Leaves (fun y => ∀ i, (st (y.2.1 i)).pub = y.1 ∧ ∀ k, (st (y.2.1 i)).desk.approved k = none) S.setup
  step : ∀ i n x c s, Leaves (fun a => a.1.2 = [] ∧ Approves (st s) n x.getLeft? (st a.2)) (S.step i n x c s)
/-- Each approval on a desk and each binding has its command in the log. -/
structure Logged (st : S.State → State Γ) (C : Finset (Party Γ)) (g : Config S) (B : Set (Party Γ × Content Γ)) : Prop where
  bad : ∀ i, g.log.Corrupt i ↔ i ∈ C
  quiet : ∀ i n y, ¬ g.log.Noted i n y
  pub : ∀ i, (st (g.state i)).pub = g.log.pub
  desk : ∀ i k r, (st (g.state i)).desk.approved k = some r → g.log.Started i k (.sign ⟨holding g.log.pub, r.1, r.2, none⟩)
  bound : ∀ z ∈ B, ∃ k, g.log.Started z.1 k (.sign ⟨holding g.log.pub, univ.map z.2.L.S.toEmbedding, z.2.msg, none⟩)
theorem Logged.note {g : Config S} {B} (h : Logged st C g B) (x a) :
    Logged st C g (B ∪ bindings S plain (fun i => (st (g.state i)).desk) x a) := by
  refine { h with bound := fun z hz => hz.elim (h.bound z) fun hz => ?_ }
  unfold bindings at hz
  split at hz
  · obtain ⟨rfl, k, -, -, -, -, -, -, -, e, -⟩ := hz
    exact ⟨k, h.desk _ _ _ e⟩
  · exact hz.elim
theorem Logged.answer (K : Keeps S st) {g : Config S} {B} (h : Logged st C g B) (x) :
    Leaves (fun r => Logged st C r.2 B) ((Model.static fun _ => Γ.row.f).answer x g) := by
  cases x with
  | oracle x => exact fun _ => h
  | corrupt i => rw [Model.answer, if_neg fun k => k.1]; exact h
  | ideal c x =>
    rw [Model.answer]; split_ifs
    exacts [Leaves.map _ (.of_forall (fun _ => { h with }) _), h]
  | step i n y =>
    rw [Model.answer]; split_ifs
    swap; · exact h
    intro u
    refine (leaves_served (S.link g.log.Corrupt i) (K.step i n y u (g.state i)) g.shared).bind ?_
    rintro ⟨⟨⟨o, l⟩, s⟩, z⟩ ⟨rfl, e, k⟩
    have more {j m t} (q : g.log.Started j m t) : (g.log.add (.step i n y o [])).Started j m t :=
      let ⟨a, b, q⟩ := q; ⟨a, b, List.mem_cons_of_mem _ q⟩
    suffices ∀ t : Party Γ → S.State, (∀ j, j = i ∧ t j = s ∨ t j = g.state j) →
        Logged st C ⟨g.log.add (.step i n y o []), t, z⟩ B from this _ (update_cases _ _ _)
    intro t ht
    refine ⟨fun j => by simpa [Log.Corrupt, Log.add] using h.bad j, fun j m t ⟨a, b, c, d, q⟩ => ?_, fun j => ?_, fun j m r q => ?_,
      fun z hz => (h.bound z hz).imp fun _ => more⟩
    · rcases List.mem_cons.1 d with d | d
      · cases d; cases q
      · exact h.quiet j m t ⟨a, b, c, d, q⟩
    · rcases ht j with ⟨rfl, c⟩ | c <;> simp only [c]
      exacts [e.trans (h.pub j), h.pub j]
    · rcases ht j with ⟨rfl, c⟩ | c <;> simp only [c] at q
      · rcases k m r q with a | ⟨rfl, a⟩
        · exact more (h.desk j m r a)
        · rw [h.pub] at a
          obtain rfl := Sum.getLeft?_eq_some_iff.1 a
          exact ⟨o, [], List.mem_cons_self⟩
      · exact more (h.desk j m r q)
/-- A complete content gives the approvals of level 4. -/
theorem Logged.verdict (K : Keeps S st) {g : Config S} {B} (h : Logged st C g B) {f : Forgery (types Γ)}
    (P : (Model.static fun _ => Γ.row.f).Protects g.log (strictAt 4) f.origin)
    (N : (Model.static fun _ => Γ.row.f).New g.log g.log.Approved false 4 f) : ¬ ∃ x : Content Γ, x.msg = f.msg ∧ x.Complete C B := by
  rintro ⟨x, e, all⟩
  have o : f.origin = holding g.log.pub := P.1.elim (K.given _ _) fun ⟨_, _, i, _, n, _, _, k⟩ => (h.quiet i n _ k).elim
  have ok (i) (hi : i ∈ univ.map x.L.S.toEmbedding) (hc : i ∉ C) :
      g.log.Approved i ⟨holding g.log.pub, univ.map x.L.S.toEmbedding, f.msg, none⟩ := by
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact ⟨_, K.card .., e ▸ h.bound _ (all j hc)⟩
  have bad (i) (hc : i ∈ C) : ¬ (Model.static fun _ => Γ.row.f).Honest g.log f.origin i :=
    fun k => k.2 ⟨i, K.card .., (h.bad i).2 hc, fun q => q.1⟩
  refine N _ .first ⟨⟨holding g.log.pub, univ.map x.L.S.toEmbedding, f.msg, none⟩, ⟨o.symm, rfl⟩, ?_,
    fun i hi k => ok i hi fun q => bad i q k, fun q => nomatch q⟩
  refine le_trans ?_ (card_le_card (s := univ.map x.L.S.toEmbedding) fun i hi => mem_filter.2 ⟨by rw [o]; exact mem_univ _, ?_⟩)
  · rw [o]; simp [holding]
  · exact (Classical.em (i ∈ C)).elim (fun q => .inr (bad i q)) fun q => .inl (ok i hi q)
theorem below (K : Keeps S st) (A : Adversary S (Forgery (types Γ))) :
    ((Model.static fun _ => Γ.row.f).game C ((Model.static fun _ => Γ.row.f).unapproved 4) A).Below
      (game S plain (fun s => (st s).desk) C A) := by
  simp only [Model.game, Model.play, game, bind_assoc]
  refine below_leaves K.setup fun ⟨p, s, z⟩ first => ?_
  obtain ⟨v, hv⟩ : ∃ v, ∀ d : ∀ i, Decidable (i ∈ C), (fun i => @ite _ (i ∈ C) (d i) (some (s i)) none) = v :=
    ⟨fun i => if i ∈ C then some (s i) else none, fun _ => funext fun _ => by congr⟩
  simp only [hv]
  rw [← serve_noting _ (fun x a g => bindings S plain (fun i => (st (g.state i)).desk) x a) _ (_, ∅), bind_map_left]
  refine below_leaves (Leaves.serve (B := fun u : Config S × Set (Party Γ × Content Γ) => Logged st C u.1 u.2) _
    (fun x u h => ?_) _ _ ?_) ?_
  · exact Leaves.map _ ((h.answer K x).mono fun r k => k.note x r.1)
  · exact ⟨by simp [Log.Corrupt], by simp [Log.Noted], fun i => (first i).1,
      fun i k r e => (nomatch ((first i).2 k).symm.trans e), fun _ => False.elim⟩
  rintro ⟨f, g, B⟩ h
  simp only [Model.unapproved, Model.forged, Model.valid, bind_assoc, pure_bind]
  exact .right _ fun _ => .pure fun ⟨a, b⟩ => ⟨a, h.verdict K a.2 b⟩
end Any

theorem keeps_scheme : Keeps (scheme Γ) id :=
  ⟨fun _ _ => rfl, fun _ _ => id, fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩,
    fun i n x _ s => Leaves.map _ ((step_approves s i n x).mono fun _ h => ⟨rfl, h⟩)⟩

theorem keeps_whole (κ : Arith Γ) : Keeps (whole κ) (·.state) := by
  refine ⟨fun _ _ => rfl, fun _ _ => id, fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun i n x _ s =>
    Leaves.map _ (Leaves.mono (P := fun a => Approves s.state n x.getLeft? a.2.state) ?_ fun _ h => ⟨rfl, h⟩)⟩
  have old (y out) : Leaves (fun a => Approves s.state n y.getLeft? a.2.state) (s.old i n y out) :=
    Leaves.map _ (leaves_via _ (step_approves s.state i n y))
  have sends (s' : Signer κ) (o L j v) : Leaves (fun a => a.2.state = s'.state) (s'.sends n o L j v) :=
    Leaves.map _ (.of_forall (fun _ => rfl) _)
  have any {α β : Type} {P : β → Prop} (p : κ.Code α) {f : α → κ.Code β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
    (Leaves.of_forall (fun _ => trivial) p).bind fun a _ => h a
  have elim {α β : Type} {P : β → Prop} (o : Option α) {p : κ.Code β} {f : α → κ.Code β} (h : Leaves P p)
      (k : ∀ a, Leaves P (f a)) : Leaves P (o.elim p f) := by cases o; exacts [h, k _]
  unfold Signer.step
  split
  · exact old (.inl _) _
  · refine (old (.inr _) none).bind fun a h => ?_
    cases a.2.running n
    exacts [h, (sends ..).mono fun _ e => e ▸ h]
  · exact old (.inr _) _
  · refine elim _ (old (.inr _) _) fun ⟨L, j, _⟩ => ?_
    dsimp only
    split_ifs
    exacts [any _ fun o => elim o (old (.inr _) _) fun _ => (sends ..).mono fun _ e => e ▸ .same, old (.inr _) _]
  · cases s.running n
    exacts [old (.inr _) _, any _ fun _ => old (.inr _) _]

theorem stronger : Stronger :=
  ⟨fun _ _ A => (below keeps_scheme A).pr _, fun _ κ _ A => (below (keeps_whole κ) A).pr _⟩
end Pingo.Game.Contents
