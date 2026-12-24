import MoulinUnaided.Proof.Shared.LinkWitEngine
import MoulinUnaided.Proof.Whole.Committees.KeyBridgeBase
import MoulinUnaided.Proof.Whole.Committees.OnePathLow
import MoulinUnaided.Proof.Whole.Committees.PathGateCom
open Common Common.Coin MoulinUnaided.Engine.Witness
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins)
open Common (Layer)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I I' Q Q' α α' β β' γ γ' ι : Type} {R : Q → Type} {R' : Q' → Type} {B : Net G T I R}
  {B' : Net G T I' R'} {N : Hosts G} (x : B.Q) (x' : B'.Q) (ρ : B'.R x' → B.R x)

inductive Par (E : β → β' → Prop) : Bool → Lay B N β → Lay B' N β' → Prop
  | ret {n a a'} : E a a' → Par E n (.ret a) (.ret a')
  | coin {n m k k'} : (∀ i, Par E n (k i) (k' i)) → Par E n (.coin m k) (.coin m k')
  | go (w) {k k'} : (∀ r d, Par E false (k (ρ r, d)) (k' (r, d))) → Par E true (.ask (.go x w) k) (.ask (.go x' w) k')
  | logged {n} (i m d y) {k k'} : (∀ r, Par E n (k r) (k' r)) → Par E n (.ask (.logged i m d y) k) (.ask (.logged i m d y) k')
  | sealed {n} (d i j) {k k'} : (∀ r, Par E n (k r) (k' r)) → Par E n (.ask (.sealed d i j) k) (.ask (.sealed d i j) k')
  | refit (t m π r) {k k'} : (∀ r, Par E false (k (ρ r)) (k' r)) →
      Par E false (.ask (.refit x t m π (ρ r)) k) (.ask (.refit x' t m π r) k')
  | svc {n} (y) {k k'} : (∀ r, Par E n (k r) (k' r)) → Par E n (.ask (.svc y) k) (.ask (.svc y) k')
inductive Both : Lay B N β → Lay B' N β → Prop
  | ret (a) : Both (.ret a) (.ret a)
  | coin {m k k'} : (∀ i, Both (k i) (k' i)) → Both (.coin m k) (.coin m k')
  | logged (i m d y) {k k'} : (∀ r, Both (k r) (k' r)) → Both (.ask (.logged i m d y) k) (.ask (.logged i m d y) k')
  | sealed (d i j) {k k'} : (∀ r, Both (k r) (k' r)) → Both (.ask (.sealed d i j) k) (.ask (.sealed d i j) k')
  | svc (y) {k k'} : (∀ r, Both (k r) (k' r)) → Both (.ask (.svc y) k) (.ask (.svc y) k')
variable {x x' ρ} {p : Lay B N β} {p' : Lay B' N β}
theorem Both.next {E : γ → γ' → Prop} {n} {f : β → Lay B N γ} {f' : β → Lay B' N γ'} (h : Both p p')
    (hf : ∀ a, Par x x' ρ E n (f a) (f' a)) : Par x x' ρ E n (p >>= f) (p' >>= f') := by
  induction h with
  | ret a => exact hf a
  | coin _ ih => exact .coin ih
  | logged _ _ _ _ _ ih => exact .logged _ _ _ _ ih
  | sealed _ _ _ _ ih => exact .sealed _ _ _ ih
  | svc _ _ ih => exact .svc _ ih
theorem Both.bind {f : β → Lay B N γ} {f' : β → Lay B' N γ} (h : Both p p') (hf : ∀ a, Both (f a) (f' a)) :
    Both (p >>= f) (p' >>= f') := by
  induction h with
  | ret a => exact hf a
  | coin _ ih => exact .coin ih
  | logged _ _ _ _ _ ih => exact .logged _ _ _ _ ih
  | sealed _ _ _ _ ih => exact .sealed _ _ _ ih
  | svc _ _ ih => exact .svc _ ih
theorem Both.pure (a : β) : Both (B := B) (B' := B') (N := N) (Pure.pure a) (Pure.pure a) := .ret a
theorem Both.ite {c : Prop} [Decidable c] {q q'} (h : Both p p') (h' : Both q q') : Both (if c then p else q) (if c then p' else q') := by
  split
  exacts [h, h']
theorem Par.ite {E : γ → γ' → Prop} {n} {c : Prop} [Decidable c] {p q : Lay B N γ} {p' q' : Lay B' N γ'} (h : Par x x' ρ E n p p')
    (h' : Par x x' ρ E n q q') : Par x x' ρ E n (if c then p else q) (if c then p' else q') := by
  split
  exacts [h, h']
theorem Par.iff {E : γ → γ' → Prop} {n} {c c' : Prop} [Decidable c] [Decidable c'] {p q : Lay B N γ} {p' q' : Lay B' N γ'} (e : c' ↔ c)
    (h : Par x x' ρ E n p p') (h' : Par x x' ρ E n q q') : Par x x' ρ E n (if c then p else q) (if c' then p' else q') := by
  by_cases k : c
  · rwa [if_pos k, if_pos (e.2 k)]
  · rwa [if_neg k, if_neg (mt e.1 k)]
theorem both_svc (y : Svc N T) : Both (B := B) (B' := B') (svc y) (svc y) := .svc y .ret
theorem both_each {n} {f : Fin n → Lay B N β} {f' : Fin n → Lay B' N β} (h : ∀ i, Both (f i) (f' i)) :
    Both (each n f) (each n f') := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .ret _
theorem both_family [Fintype ι] {f : ι → Lay B N β} {f' : ι → Lay B' N β} (h : ∀ i, Both (f i) (f' i)) : Both (Moulin.Engine.family f) (Moulin.Engine.family f') :=
  (both_each fun _ => h _).bind fun _ => .ret _
theorem both_pairs {P} {d : β} {f : Moulin.Engine.Party G → Moulin.Engine.Party G → Lay B N β} {f' : Moulin.Engine.Party G → Moulin.Engine.Party G → Lay B' N β} (h : ∀ a b, Both (f a b) (f' a b)) :
    Both (pairs P d f) (pairs P d f') := both_family fun a => both_family fun b => (h a b).ite (.pure _)
theorem both_all {f : ι → Lay B N Bool} {f' : ι → Lay B' N Bool} (h : ∀ i, Both (f i) (f' i)) (l : List ι) :
    Both (l.allM f) (l.allM f') := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => exact (h a).bind fun | true => ih | false => .ret _
variable (ρ) in
def Same (a : Option (B.R x × Shown G) × Notes N T) (a' : Option (B'.R x' × Shown G) × Notes N T) : Prop :=
  a.1 = a'.1.map (fun y => (ρ y.1, y.2)) ∧ a.2 = a'.2
variable {K : Kem} {nb : ℕ} {pk tab} {a : Aim G T} {e e' : Given G}
structure Names (a : Aim G T) (e e' : Given G) : Prop where
  near : ∀ i, Keyed a.task a.seat i → e'.pk i = e.pk i ∧ e'.ct i = e.ct i
  rest : e'.seed = e.seed ∧ e'.tags = e.tags ∧ e'.seals = e.seals
theorem par_refit (t m π r) (u : Notes N T) : Par (N := N) x x' ρ (Same ρ) false
    ((fun r => (some (r, {}), u)) <$> Coin.call (Low.refit x t m π (ρ r))) ((fun r => (some (r, {}), u)) <$> Coin.call (Low.refit x' t m π r)) :=
  .refit _ _ _ _ fun _ => .ret ⟨rfl, rfl⟩
theorem par_adds (h : Names a e e') (u r done) : Par (N := N) x x' ρ (Same ρ) false (adds K true tab x a e u (ρ r) done)
    (adds K true tab x' a e' u r done) := by
  have own : (fun i => if ¬ Keyed a.task a.seat i then none else if i ∈ G.C then some (Sum.inr (K.enc (e'.pk i) (e'.seed i))) else
      (u.slot a.task a.seat i).map Sum.inl) = fun i => if ¬ Keyed a.task a.seat i then none else
      if i ∈ G.C then some (Sum.inr (K.enc (e.pk i) (e.seed i))) else (u.slot a.task a.seat i).map Sum.inl := funext fun i => by
    by_cases k : Keyed a.task a.seat i
    · rw [(h.near i k).1, h.rest.1]
    · rw [if_pos k, if_pos k]
  unfold adds
  rcases done with _ | _ | _ | _ | _ <;> rcases u.rid a.run with _ | rid <;> dsimp only <;>
    first | exact .ret ⟨rfl, rfl⟩ | skip
  iterate 2 exact .ret ⟨by simp only [Option.map_some, fun i => congrFun own i], by rw [own]⟩
  all_goals repeat' first
    | exact Par.ret ⟨rfl, rfl⟩ | exact par_refit _ _ _ _ _ | exact Both.pure _ | exact both_svc _ | exact Both.sealed _ _ _ .ret
    | exact Both.logged _ _ _ _ .ret | with_reducible apply Par.ite | with_reducible apply Both.ite | with_reducible apply both_family
    | with_reducible apply both_pairs | with_reducible apply both_all | with_reducible apply Both.next
    | with_reducible apply Both.bind | intro _
theorem par_moves (h : Names a e e') (hr : ∀ t, B'.record t = B.record t) (u) :
    Par (N := N) x x' ρ (Same ρ) true (moves K true pk tab x a e u) (moves K true pk tab x' a e' u) := by
  have go (w) : Par (N := N) x x' ρ (Same ρ) true (Coin.call (Low.go x w) >>= fun y => adds K true tab x a e u y.1 y.2)
      (Coin.call (Low.go x' w) >>= fun y => adds K true tab x' a e' u y.1 y.2) := .go _ fun _ _ => par_adds h ..
  unfold moves
  obtain ⟨run, j, t, _ | ⟨rid, label⟩ | ⟨n, d, y⟩ | _⟩ := a
  · exact Par.iff (and_congr_right fun _ => and_congr (forall₂_congr fun i k => by rw [(h.near i k).1]) (by rw [hr])) (go _)
      (.ret ⟨rfl, rfl⟩)
  · refine Par.iff (not_congr (forall₂_congr fun i k => by rw [(h.near i k).2])) (.ret ⟨rfl, rfl⟩)
      (.go _ fun r d => Par.ite (.ret ⟨rfl, rfl⟩) ((both_family fun i => ?_).next fun _ => par_adds h ..))
    dsimp only
    by_cases k : Keyed t j i
    · rw [if_pos k, (h.near i k).2, hr]
      rcases u.own run i with _ | _ | _
      · exact .ret _
      · exact both_svc _
      · dsimp only
        split
        exacts [both_svc _, .ret _]
    · rw [if_neg k, hr]; exact .ret _
  · dsimp only
    rcases u.rid run with _ | rid
    · exact .ret ⟨rfl, rfl⟩
    have o : e'.opened = e.opened := by funext n t j i; simp only [Given.opened, h.rest.2.2]
    dsimp only
    rw [h.rest.2.1, h.rest.2.2, o]
    repeat' first
      | exact Par.ret ⟨rfl, rfl⟩ | exact par_refit _ _ _ _ _ | exact go _ | exact Both.pure _ | exact both_svc _ | exact Both.sealed _ _ _ .ret
      | exact Both.logged _ _ _ _ .ret | with_reducible apply Par.ite | with_reducible apply Both.ite | with_reducible apply both_family
      | with_reducible apply both_pairs | with_reducible apply both_all | with_reducible apply Both.next
      | with_reducible apply Both.bind | intro _
  · exact go _

variable {Λ : Layer I R α (Public N) Nothing Bool} {Λ' : Layer I' R' α' (Public N) Nothing Bool}
  (Ω : (y : Empty ⊕ Λ.Z ⊕ Ora N T) → Two Nothing (Two Λ.V Ora.Reply) y)
def down : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y | .inl e => e.elim | .inr z => Ω (.inr (.inl z))
variable {Ω} in
theorem walk_inside {q : Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β} {a} : Walk Ω (inside Λ q) a ↔ Walk (down Ω) q a :=
  ⟨fun h => ProtocolView.Path.of_raise (Walk.of_via (O' := Ω) (fun _ _ => walk_call.1) h),
    fun h => Walk.via (O := fun z => down Ω (.inr z)) (fun z => Walk.call (O := Ω) (.inr (.inl z))) (to_raise h)⟩
variable (x x' ρ) (Ω' : (y : Empty ⊕ Λ'.Z ⊕ Ora N T) → Two Nothing (Two Λ'.V Ora.Reply) y) (S : Sight B Λ.σ) (S' : Sight B' Λ'.σ)
  (μ : B.μ → B'.μ) (L : Λ.σ → Λ'.σ → Prop) (F : B.μ → Λ.σ → Prop) (A : Aim G T → Prop)
structure Carries : Prop where
  aim : ∀ m z z' r z₁, L z z' → F m z → Walk.Under (down Ω) Λ.host (ofCoins (B.aim x m)) z r z₁ →
    ∃ z₁', Walk.Under (down Ω') Λ'.host (ofCoins (B'.aim x' (μ m))) z' r z₁' ∧ L z₁ z₁' ∧ F m z₁ ∧ ∀ a ∈ r, A a
  go : ∀ w m z z' r z₁, L z z' → F m z → Walk.Under (down Ω) Λ.host (ofCoins (B.go x w m)) z r z₁ →
    ∃ r' z₁', Walk.Under (down Ω') Λ'.host (ofCoins (B'.go x' w (μ m))) z' ((r', r.1.2), μ r.2) z₁' ∧ r.1.1 = ρ r' ∧ L z₁ z₁'
  reads : ∀ m z z', L z z' → S'.logged (μ m, z') = S.logged (m, z) ∧ S'.sealed z' = S.sealed z
  refit : ∀ t n π r z z', L z z' → (S.refit x t n π (ρ r, z)).1 = ρ (S'.refit x' t n π (r, z')).1 ∧
    L (S.refit x t n π (ρ r, z)).2 (S'.refit x' t n π (r, z')).2
variable {x x' ρ Ω Ω' S S' μ L F A} {f : Public N → Prf G T} {k : Drawn N} {ora : Drawn N → (y : Ora N T) → Above Λ T Nothing y.Reply}
  {ora' : Drawn N → (y : Ora N T) → Above Λ' T Nothing y.Reply} (ho : ∀ k y a, Walk Ω (ora k y) a → Walk Ω' (ora' k y) a)
include ho
theorem store_both {q : Common.Prog (Ora N T) Ora.Reply β} {a} (h : Walk Ω (q.via (ora k)) a) : Walk Ω' (q.via (ora' k)) a := by
  induction q with
  | ret b => cases h; exact .ret _
  | draw _ g ih => cases h with | draw y hy h => exact .draw y hy (ih y h)
  | ask y g ih => obtain ⟨v, h1, h2⟩ := Walk.split (p := ora k y) h; exact (ho k y v h1).bind (ih v h2)
theorem both_runs {p : Lay B N β} {p' : Lay B' N β'} {E n} (C : Carries x x' ρ Ω Ω' S S' μ L F A) (h : Par x x' ρ E n p p') {m z v z' a s₁}
    (w : Walk.Under Ω (inner f Λ S 0 ora k) (ofCoins p) (m, z, v) a s₁) (l : L z z') (hF : n = true → F m z) :
    ∃ a' z₁', Walk.Under Ω' (inner f Λ' S' 0 ora' k) (ofCoins p') (μ m, z', v) a' (μ s₁.1, z₁', s₁.2.2) ∧ E a a' ∧ L s₁.2.1 z₁' := by
  have ask {y : Low B N} {g : y.Reply → Lay B N β} {s} (w : Walk.Under Ω (inner f Λ S 0 ora k) (ofCoins (.ask y g)) s a s₁) :
      ∃ r t, Walk Ω (inner f Λ S 0 ora k y s) (r, t) ∧ Walk.Under Ω (inner f Λ S 0 ora k) (ofCoins (g r)) t a s₁ :=
    let ⟨r, h1, h2⟩ := Walk.split (p := inner f Λ S 0 ora k y s) w; ⟨r.1, r.2, h1, h2⟩
  have tell {y : Low B' N} {g : y.Reply → Lay B' N β'} {s r t a s₂} (h1 : Walk Ω' (inner f Λ' S' 0 ora' k y s) (r, t))
      (h2 : Walk.Under Ω' (inner f Λ' S' 0 ora' k) (ofCoins (g r)) t a s₂) : Walk.Under Ω' (inner f Λ' S' 0 ora' k) (ofCoins (.ask y g)) s a s₂ :=
    h1.bind h2
  induction h generalizing m z v z' with
  | ret e => cases w; exact ⟨_, z', .ret _, e, l⟩
  | coin _ ih => cases w with | draw i hi w => exact (ih i w l hF).imp fun _ => .imp fun _ h => ⟨.draw i hi h.1, h.2⟩
  | go y _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    obtain ⟨⟨⟨⟨r, d⟩, m₁⟩, z₁⟩, h3, e⟩ := walk_map.1 h1
    cases e
    obtain ⟨r', z₁', q, rfl, l₁⟩ := C.go y m z z' _ z₁ l (hF rfl) (walk_inside.1 h3)
    exact (ih r' d h2 l₁ nofun).imp fun _ => .imp fun _ h => ⟨tell ((walk_inside.2 q).map _) h.1, h.2⟩
  | logged i n d y _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    cases walk_pure.1 h1
    exact (ih _ h2 l hF).imp fun _ => .imp fun _ h => ⟨tell (walk_pure.2 (by rw [(C.reads m z z' l).1])) h.1, h.2⟩
  | sealed d i j _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    cases walk_pure.1 h1
    exact (ih _ h2 l hF).imp fun _ => .imp fun _ h => ⟨tell (walk_pure.2 (by rw [(C.reads m z z' l).2])) h.1, h.2⟩
  | refit t n π r _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    cases walk_pure.1 h1
    have c := C.refit t n π r z z' l
    rw [c.1] at h2
    exact (ih _ h2 c.2 nofun).imp fun _ => .imp fun _ h => ⟨tell (.pure _) h.1, h.2⟩
  | svc y _ ih =>
    obtain ⟨_, _, h1, h2⟩ := ask w
    obtain ⟨r, h3, e⟩ := walk_map.1 h1
    cases e
    exact (ih _ h2 l hF).imp fun _ => .imp fun _ h => ⟨tell ((store_both ho h3).map _) h.1, h.2⟩
variable (μ L) in
def Level (s : Drawn N × Notes N T × B.μ × Λ.σ × Vault N T) (s' : Drawn N × Notes N T × B'.μ × Λ'.σ × Vault N T) : Prop :=
  ∃ z', s' = (s.1, s.2.1, μ s.2.2.1, z', s.2.2.2.2) ∧ L s.2.2.2.1 z'
variable {s s₁ : Drawn N × Notes N T × B.μ × Λ.σ × Vault N T} {s' : Drawn N × Notes N T × B'.μ × Λ'.σ × Vault N T}
theorem go_both (C : Carries x x' ρ Ω Ω' S S' μ L F A) (hr : ∀ t, B'.record t = B.record t) (hA : ∀ a, A a → Names a e e') {y}
    (h : Walk Ω (atopHost K nb f Λ S 0 ora (.go x e) s) (y, s₁)) (l : Level μ L s s') (hF : F s.2.2.1 s.2.2.2.1) :
    ∃ y' s₁', Walk Ω' (atopHost K nb f Λ' S' 0 ora' (.go x' e') s') (y', s₁') ∧ y = y'.map (fun a => (ρ a.1, a.2)) ∧ Level μ L s₁ s₁' := by
  obtain ⟨k, u, m, z, v⟩ := s
  obtain ⟨z', rfl, l⟩ := l
  obtain ⟨⟨b, t⟩, h1, e₁⟩ := walk_map.1 h
  cases e₁
  obtain ⟨_, h2, h3⟩ := Walk.split (p := inner f Λ S 0 ora k (.aim x) (m, z, v)) h1
  obtain ⟨⟨o, z₂⟩, h4, rfl⟩ := walk_map.1 h2
  obtain ⟨z₂', q, l₂, f₂, a₂⟩ := C.aim m z z' o z₂ l hF (walk_inside.1 h4)
  have fin {p p'} (hp : Par x x' ρ (Same ρ) true p p') (w : Walk.Under Ω (inner f Λ S 0 ora k) (ofCoins p) (m, z₂, v) b t) :=
    both_runs ho C hp w l₂ fun _ => f₂
  rcases o with _ | a
  · obtain ⟨b', z₃, w, e₂, l₃⟩ := fin (p' := (fun r : B'.R x' × Done T => (some (r.1, {}), u)) <$> Coin.call (Low.go x' 0))
      (.go _ fun _ _ => .ret ⟨rfl, rfl⟩) h3
    exact ⟨_, _, Walk.map _ (Walk.bind ((walk_inside.2 q).map _) w), e₂.1, z₃, by rw [e₂.2], l₃⟩
  · obtain ⟨b', z₃, w, e₂, l₃⟩ := fin (Par.ite (q := moves ..) (p' := pure (none, u)) (.ret ⟨rfl, rfl⟩) (par_moves (hA a (a₂ a rfl)) hr u)) h3
    exact ⟨_, _, Walk.map _ (Walk.bind ((walk_inside.2 q).map _) w), e₂.1, z₃, by rw [e₂.2], l₃⟩
theorem store_runs {p : Lay B N β} {p' : Lay B' N β} (h : Both p p') (hr : ∀ m z z', L z z' → S'.logged (μ m, z') = S.logged (m, z) ∧
    S'.sealed z' = S.sealed z) {m z v z' a s₁} (w : Walk.Under Ω (inner f Λ S 0 ora k) (ofCoins p) (m, z, v) a s₁) (l : L z z') :
    Walk.Under Ω' (inner f Λ' S' 0 ora' k) (ofCoins p') (μ m, z', v) a (μ m, z', s₁.2.2) ∧ s₁.1 = m ∧ s₁.2.1 = z := by
  induction h generalizing v with
  | ret e => cases w; exact ⟨.ret _, rfl, rfl⟩
  | coin _ ih => cases w with | draw i hi w => exact (ih i w).imp_left (.draw i hi)
  | logged i n d y _ ih =>
    exact ⟨Walk.bind (a := (decide (S.logged (m, z) i n d y), μ m, z', v)) (walk_pure.2 (by rw [(hr m z z' l).1])) (ih _ w).1, (ih _ w).2⟩
  | sealed d i j _ ih =>
    exact ⟨Walk.bind (a := (S.sealed z d i j, μ m, z', v)) (walk_pure.2 (by rw [(hr m z z' l).2])) (ih _ w).1, (ih _ w).2⟩
  | svc y _ ih =>
    obtain ⟨_, h1, h2⟩ := Walk.split (p := inner f Λ S 0 ora k (.svc y) (m, z, v)) w
    obtain ⟨r, h3, rfl⟩ := walk_map.1 h1
    exact (ih _ h2).imp_left fun h => Walk.bind ((store_both ho h3).map _) h
omit ho in
theorem back {P : Λ.σ → Prop} (hh : ∀ c z r z₁, Walk (down Ω) (Λ.host c z) (r, z₁) → P z₁ → P z)
    (hs : ∀ x t n π r z, P (S.refit x t n π (r, z)).2 → P z) {c y} (h : Walk Ω (atopHost K nb f Λ S 0 ora c s) (y, s₁))
    (hP : P s₁.2.2.2.1) : P s.2.2.2.1 := by
  obtain ⟨⟨b, t⟩, h1, e₁⟩ := walk_map.1 h
  cases e₁
  refine Walk.Under.back (F := fun s => P s.2.1) (fun c ⟨m, z, v⟩ r s₁ w p => ?_) h1 hP
  cases c with
  | aim x => obtain ⟨_, u, e⟩ := walk_map.1 w; cases e; exact Walk.Under.back hh (walk_inside.1 u) p
  | go x _ => obtain ⟨_, u, e⟩ := walk_map.1 w; cases e; exact Walk.Under.back hh (walk_inside.1 u) p
  | ora x => obtain ⟨_, u, e⟩ := walk_map.1 w; cases e; exact hh _ _ _ _ (walk_inside.1 u) p
  | refit => cases w; exact hs _ _ _ _ _ _ p
  | svc => obtain ⟨_, w, e⟩ := walk_map.1 w; cases e; exact p
  | logged => cases w; exact p
  | sealed => cases w; exact p
end MoulinUnaided.Whole.Pairwise.OnHosts.Carry
