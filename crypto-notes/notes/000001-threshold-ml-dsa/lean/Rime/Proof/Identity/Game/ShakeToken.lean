import Rime.Proof.Identity.Game.ShakeTokenMove
import Rime.Proof.Identity.Game.ShakeTokenStep
import Rime.Proof.Shake.ForgeGames
open Common.Hop Rime.Model Rime.Shake.Identity.Token
noncomputable section
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
namespace Token
open Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge Rime.Shake.Swing
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
def es : Stage ρ.n σ → Stage ρ.n σ | .wait e s x => .wait e s (em x) | st => st
abbrev Stages (n : ℕ) (σ : Type) := List (Fin n × Stage n σ)
def eg (l : Stages ρ.n σ) : Stages ρ.n σ := l.map fun y => (y.1, es y.2)
def Side (l : Stages ρ.n σ) (s : Now (Tm W₀ lab σ)) : Prop := ∀ m z, markAt s m = some z →
  (z.2 = none ∧ z.1.1.1 ≠ []) ∧ ∀ j e x y, l[m]? = some (j, .wait e x y) → z = y
structure Rel (n : Notes ρ (marked W₀ lab σ) σ) (t : St W₀ lab σ) (n' : Notes ρ (marked W₀ lab σ) σ) (t' : St W₀ lab σ) : Prop where
  (vk : n.vk = n'.vk) (params : n.params = n'.params) (runs : eg n.runs = eg n'.runs) (up : Upper t t') (low : en t.now = en t'.now)
  (left : Side n.runs t.now) (right : Side n'.runs t'.now)
theorem Side.less {l : Stages ρ.n σ} {s u : Now (Tm W₀ lab σ)} (h : Side l s) (e : Less s u) : Side l u := fun m z a => h m z (e m z a)
theorem Side.more {l : Stages ρ.n σ} {s : Now (Tm W₀ lab σ)} (h : Side l s) (j) : Side (l ++ [(j, .live)]) s := fun m z a =>
  ⟨(h m z a).1, fun k e x y b => by
    by_cases c : m < l.length
    · exact (h m z a).2 k e x y ((List.getElem?_append_left c).symm.trans b)
    · rw [List.getElem?_append_right (not_lt.1 c)] at b
      cases List.mem_singleton.1 (List.mem_of_getElem? b)⟩
theorem Side.set {l : Stages ρ.n σ} {s u : Now (Tm W₀ lab σ)} (h : Side l s) {m y x} (e : Sets m (mk y x) s u) (n : y.1 ≠ []) (j) {st}
    (w : ∀ e r z, st = .wait e r z → z = mk y x) : Side (l.set m (j, st)) u := fun k z a => by
  rcases e k z a with ⟨c, b⟩ | ⟨rfl, rfl⟩
  · exact ⟨(h k z b).1, fun i e r v d => (h k z b).2 i e r v (by rwa [List.getElem?_set_ne (Ne.symm c)] at d)⟩
  · refine ⟨⟨rfl, n⟩, fun i e r v d => ?_⟩
    rw [List.getElem?_set_self'] at d
    obtain ⟨_, -, d⟩ := Option.map_eq_some_iff.1 d
    exact (w e r v (congrArg Prod.snd d)).symm
theorem Side.bare {l : Stages ρ.n σ} {s : Now (Tm W₀ lab σ)} (h : Side l s) (m j) {st} (w : ∀ e r z, st ≠ .wait e r z) :
    Side (l.set m (j, st)) s := fun k z a => ⟨(h k z a).1, fun i e r v d => by
  by_cases c : m = k
  · subst c
    rw [List.getElem?_set_self'] at d
    obtain ⟨_, -, d⟩ := Option.map_eq_some_iff.1 d
    exact (w e r v (congrArg Prod.snd d)).elim
  · exact (h k z a).2 i e r v (by rwa [List.getElem?_set_ne c] at d)⟩
theorem eg_set {l l' : Stages ρ.n σ} (h : eg l = eg l') (m j) {st st'} (e : es st = es st') : eg (l.set m (j, st)) = eg (l'.set m (j, st')) := by
  simp only [eg, List.map_set] at h ⊢; rw [h, e]
theorem es_cases {st st' : Stage ρ.n σ} (h : es st = es st') : (st = st' ∧ ∀ e r z, st ≠ .wait e r z) ∨
    ∃ e r z z', st = .wait e r z ∧ st' = .wait e r z' ∧ em z = em z' := by
  cases st <;> cases st' <;> first | exact .inl ⟨h, nofun⟩ | cases h | skip
  simp only [es, Stage.wait.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  exact .inr ⟨_, _, _, _, rfl, rfl, h⟩
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Coded C.L VK σ)
theorem bad_ne {z : Mark σ} (h : z.2 = none ∧ z.1.1.1 ≠ []) : ¬ bad = z := fun e => h.2 (e ▸ rfl)
theorem leaves_mark (vk c d s) : Leaves (fun x => ∀ z : Mark σ, z.2 = none ∧ z.1.1.1 ≠ [] → ¬ x = z) (toMark C S vk c d s) :=
  leaves_map _ fun b z h => by
    cases b
    · exact bad_ne h
    · exact fun e => by rw [← e] at h; cases h.1
theorem cp_reply (g) (p j) {st st' : Stage ρ.n σ} (h : es st = es st') (r) {o o' : Option (Mark σ)}
    (a : ∀ z ∈ o, (z.2 = none ∧ z.1.1.1 ≠ []) ∧ ∀ e x y, st = .wait e x y → z = y)
    (a' : ∀ z ∈ o', (z.2 = none ∧ z.1.1.1 ≠ []) ∧ ∀ e x y, st' = .wait e x y → z = y) :
    Cp g (Replied o o') (markReply C S p j st r) (markReply C S p j st' r) := by
  cases r with
  | two e =>
    have off : Replied o o' (.two fun j => ((e j).1, bad)) (.two fun j => ((e j).1, bad)) :=
      .inr ⟨_, _, _, rfl, rfl, fun _ => ⟨rfl, fun x u x' u' => iff_of_false (bad_ne (a x u).1) (bad_ne (a' x' u').1)⟩⟩
    rcases es_cases h with ⟨rfl, n⟩ | ⟨e₁, s, z, z', rfl, rfl, v⟩
    · cases st; exacts [cp_pure off, (n _ _ _ rfl).elim, cp_pure off]
    refine cp_both _ fun U => (cp_each (P := fun k y y' => y.1 = (e k).1 ∧ y'.1 = (e k).1 ∧ em y.2 = em y'.2 ∧
      ∀ x ∈ o, ∀ x' ∈ o', (y.2 = x ↔ y'.2 = x')) fun k => cp_both _ fun d => (cp_same (leaves_mark C S ..)).bind ?_).map
      fun y y' u => .inr ⟨fun k => (e k).1, fun k => (y k).2, fun k => (y' k).2,
        congrArg _ (funext fun k => Prod.ext (u k).1 rfl), congrArg _ (funext fun k => Prod.ext (u k).2.1 rfl), fun k => (u k).2.2⟩
    rintro m _ ⟨rfl, q⟩
    refine cp_pure ⟨rfl, rfl, ?_⟩
    dsimp only
    rw [← em_msg v]
    split_ifs
    · exact ⟨v, fun x u x' u' => iff_of_true ((a x u).2 _ _ _ rfl).symm ((a' x' u').2 _ _ _ rfl).symm⟩
    · exact ⟨rfl, fun x u x' u' => iff_of_false (bad_ne (a x u).1) (bad_ne (a' x' u').1)⟩
    · exact ⟨rfl, fun x u x' u' => iff_of_false (q x (a x u).1) (q x' (a' x' u').1)⟩
  | _ => cases st <;> cases st' <;> exact cp_pure (.inl ⟨rfl, nofun⟩)
def hb (new : Bool) : (c : ((Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) ⊕ _root_.Empty) → St W₀ lab σ →
    Prog Ground (GroundAns C) (Two (Mid ρ (marked W₀ lab σ) σ C.L) Nothing c × St W₀ lab σ)
  | .inl c, t => pHost C S new c t | .inr e, _ => e.elim
theorem serve_hashed (new) (p : Code C.L α) (f : α → Under ρ (marked W₀ lab σ) σ C.L β) (t) :
    (hashed p >>= f).serve (hb C S new) t = hashes C p >>= fun a => (f a).serve (hb C S new) t := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem settle_bare (j r) {y : Option (Message (Gm W₀ lab σ))} (h : ∀ z ∈ y, carried z = none) :
    ∃ a st, (∀ e x z, st ≠ .wait e x z) ∧ settle C j r (y.bind seen) = pure (a, st) := by
  rcases y with _ | y
  · exact ⟨_, .off, nofun, rfl⟩
  · cases y <;> first | exact ⟨_, .live, nofun, rfl⟩ | exact ⟨_, .off, nofun, rfl⟩ | cases h _ rfl
def settled (new : Bool) (n : Notes ρ (marked W₀ lab σ) σ) (m : ℕ) (j : Fin ρ.n) (r : Reply ρ (marked W₀ lab σ) σ)
    (o : Option (Message (Gm W₀ lab σ))) (t : St W₀ lab σ) :=
  (settle C j r (o.bind seen) >>= fun y => pure (y.1, { n with runs := n.runs.set m (j, y.2) })).serve (hb C S new) t
variable {C S} {g : (z : Ground) → GroundAns C z}
theorem cp_wanted {R : α × St W₀ lab σ → α × St W₀ lab σ → Prop} {t t' : St W₀ lab σ} (u : t.1 = t'.1) (j) {c b : Bytes} (l : c.length < 256)
    (a a' : Key → Now (Tm W₀ lab σ)) (f f' : Key → Option σ → α)
    (h : ∀ x x' w, R (f x w, t.put (a x)) (f' x' w, t'.put (a' x'))) :
    Cp g R (.draw (unif Key) fun x => (f x <$> wanted j (mk (c, b) x)).serve (hb C S false) (t.put (a x)))
      (.draw (unif Key) fun x => (f' x <$> wanted j (mk (c, b) x)).serve (hb C S true) (t'.put (a' x))) := by
  have e (new x) (f : Option σ → α) (t : St W₀ lab σ) : (f <$> wanted j (mk (c, b) x)).serve (hb C S new) t =
      want C S new t.1 (j, (c, b), x) >>= fun w => pure (f w, t) :=
    bind_map_left (fun w => (w, t)) (want C S new t.1 (j, (c, b), x)) fun r => pure (f r.1, r.2)
  simp only [e, ← u]
  exact cp_want t.1 j (y := (c, b)) l fun x x' w => cp_pure (h x x' w)
abbrev Out {γ : Type} (r r' : (γ × Notes ρ (marked W₀ lab σ) σ) × St W₀ lab σ) : Prop := r.1.1 = r'.1.1 ∧ Rel r.1.2 r.2 r'.1.2 r'.2
theorem Rel.keeps {n n'} {t t' u u' : St W₀ lab σ} (h : Rel n t n' t') (a : Upper u u') (b : Keeps t.now t'.now u.now u'.now) : Rel n u n' u' :=
  ⟨h.vk, h.params, h.runs, a, b.1, h.left.less b.2.1, h.right.less b.2.2⟩
theorem cp_relay (y) {n n'} {t t' : St W₀ lab σ} (h : Rel n t n' t') :
    Cp g Out ((relay C S y n).serve (hb C S false) t) ((relay C S y n').serve (hb C S true) t') := by
  obtain ⟨vk, params, l⟩ := n; obtain ⟨vk', params', l'⟩ := n'
  obtain rfl : vk = vk' := h.vk
  obtain rfl : params = params' := h.params
  cases y with
  | name p =>
    refine (cp_still (S := S) (y := .name p) trivial h.up h.low).bind fun r r' e => cp_pure ⟨rfl, ?_⟩
    have := h.keeps e.2.1 e.2.2
    dsimp only
    split_ifs
    · exact ⟨rfl, rfl, this.runs, this.up, this.low, this.left, this.right⟩
    · exact this
  | start j =>
    refine (cp_still (S := S) (y := .start j) trivial h.up h.low).bind fun r r' e => cp_pure ⟨congrArg (Option.bind · bare) e.1, ?_⟩
    have := h.keeps e.2.1 e.2.2
    dsimp only
    rw [← e.1]
    split_ifs
    · exact ⟨rfl, rfl, by simpa only [eg, List.map_append] using congrArg (· ++ _) this.runs, this.up, this.low,
        this.left.more j, this.right.more j⟩
    · exact this
  | request m y => exact (cp_still (S := S) (y := .request m y) trivial h.up h.low).bind fun r r' e => cp_pure ⟨e.1, h.keeps e.2.1 e.2.2⟩
  | recover j r =>
    cases params with
    | none => exact cp_pure ⟨rfl, h⟩
    | some p =>
      refine (congrArg₂ _ (serve_hashed ..) (serve_hashed ..)).mpr (cp_both _ fun a => ?_)
      exact (cp_still (S := S) (y := .recover j a) trivial h.up h.low).bind fun r r' e => cp_pure ⟨e.1, h.keeps e.2.1 e.2.2⟩
  | ack j gid =>
    obtain ⟨o, u, u', k, e⟩ := ack_form (stamps C 0) j gid h.low
    have v : Rel ⟨vk, params, l⟩ (t.put u) ⟨vk, params, l'⟩ (t'.put u') := h.keeps h.up k
    show Cp g Out (pHost C S false (.inl (.inr (.ack j gid))) t >>= _) (pHost C S true (.inl (.inr (.ack j gid))) t' >>= _)
    rw [host_ack, host_ack, funext fun x => congrArg _ (e x).1, funext fun x => congrArg _ (e x).2]
    cases o
    · exact cp_draw fun _ => cp_pure ⟨rfl, v⟩
    · exact cp_wanted (S := S) (g := g) (R := Out) (t := t) (t' := t') h.up.1 j Identity.short_ack (fun _ => u) (fun _ => u') (fun _ w => (w, ⟨vk, params, l⟩))
        (fun _ w => (w, ⟨vk, params, l'⟩)) fun _ _ _ => ⟨rfl, v⟩
  | deliver m r =>
    have idle : Cp g Out (pure ((none, ⟨vk, params, l⟩), t) : Prog _ _ ((Option (Sent ρ (marked W₀ lab σ) σ) × _) × _))
      (pure ((none, ⟨vk, params, l'⟩), t')) := cp_pure ⟨rfl, h⟩
    cases params with
    | none => exact idle
    | some p =>
    have c₀ := congrArg (·[m]?) h.runs
    simp only [eg, List.getElem?_map] at c₀
    rcases a : l[m]? with _ | ⟨j, st⟩ <;> rcases a' : l'[m]? with _ | ⟨j', st'⟩ <;> rw [a, a'] at c₀ <;> try (cases c₀; done)
    · simp only [relay, a, a']; exact idle
    obtain ⟨rfl, c⟩ : j = j' ∧ es st = es st' := by simpa using c₀
    have off : st' = .off ↔ st = .off := by
      rcases es_cases c with ⟨rfl, -⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ <;> simp
    simp only [relay, a, a', off]
    split_ifs
    · exact idle
    refine (congrArg₂ _ (serve_hashed ..) (serve_hashed ..)).mpr (Cp.bind ((cp_reply C S (fun z => g (.inl z)) p j c r
      (o := markAt t.now m) (o' := markAt t'.now m) (fun z b => ⟨(h.left m z b).1, fun e x y d => (h.left m z b).2 j e x y (d ▸ a)⟩)
      fun z b => ⟨(h.right m z b).1, fun e x y d => (h.right m z b).2 j e x y (d ▸ a')⟩).of_eq
      (Sim.fixed_via (fun _ => rfl) _) (Sim.fixed_via (fun _ => rfl) _)) fun q q' v => ?_)
    show Cp g Out (pHost C S false (.inl (.inr (.deliver m q))) t >>= _) (pHost C S true (.inl (.inr (.deliver m q'))) t' >>= _)
    rw [host_deliver, host_deliver, bind_map_left, bind_map_left]
    refine (cq_step (stamps C m) m h.low v).bind (fun x x' e => ?_) fun u u' ⟨y, msg, sh, ne, car, e⟩ => ?_
    · obtain ⟨b, s, w, f⟩ := settle_bare C j r e.2.1
      have k : Rel _ (t.put x.2) _ (t'.put x'.2) := h.keeps h.up e.2.2
      show Cp g Out (settled C S false ⟨vk, some p, l⟩ m j r x.1 (t.put x.2)) (settled C S true ⟨vk, some p, l'⟩ m j r x'.1 (t'.put x'.2))
      rw [← e.1, settled, settled, f]
      exact cp_pure ⟨rfl, rfl, rfl, eg_set k.runs _ _ rfl, k.up, k.low, k.left.bare m j w, k.right.bare m j w⟩
    · have rel (x x' : Key) (s s' : Stage ρ.n σ) (b : es s = es s') (d : ∀ e r z, s = .wait e r z → z = mk y x)
          (d' : ∀ e r z, s' = .wait e r z → z = mk y x') :
          Rel ⟨vk, some p, l.set m (j, s)⟩ (t.put (u x).2) ⟨vk, some p, l'.set m (j, s')⟩ (t'.put (u' x').2) :=
        ⟨rfl, rfl, eg_set h.runs _ _ b, h.up, (e x x').2.2.1, h.left.set (e x x').2.2.2.1 ne j d, h.right.set (e x x').2.2.2.2 ne j d'⟩
      show Cp g Out (.draw _ fun x => settled C S false ⟨vk, some p, l⟩ m j r (u x).1 (t.put (u x).2))
        (.draw _ fun x => settled C S true ⟨vk, some p, l'⟩ m j r (u' x).1 (t'.put (u' x).2))
      simp only [fun x => (e x x).1, fun x => (e x x).2.1]
      rcases car with ⟨b, rfl⟩ | ⟨U, P, b, rfl⟩
      · let stage (x : Key) (w : Option σ) : Stage ρ.n σ := match r, w with | .one e, some s => .wait e s (mk y x) | _, _ => .off
        have d (x w e s z) (a : stage x w = .wait e s z) : z = mk y x := by
          unfold stage at a; split at a <;> cases a; rfl
        exact cp_wanted (S := S) (g := g) (R := Out) (t := t) (t' := t') h.up.1 j sh (fun x => (u x).2) (fun x => (u' x).2)
          (fun x w => (w.map fun s => Sent.two (b, s), ⟨vk, some p, l.set m (j, stage x w)⟩))
          (fun x w => (w.map fun s => Sent.two (b, s), ⟨vk, some p, l'.set m (j, stage x w)⟩))
          fun x x' w => ⟨rfl, rel x x' _ _ (by unfold stage; split <;> rfl) (d x w) (d x' w)⟩
      · exact cp_wanted (S := S) (g := g) (R := Out) (t := t) (t' := t') h.up.1 j sh (fun x => (u x).2) (fun x => (u' x).2)
          (fun x w => (w.map fun s => Sent.sealed U P (b, s), ⟨vk, some p, l.set m (j, .off)⟩))
          (fun x w => (w.map fun s => Sent.sealed U P (b, s), ⟨vk, some p, l'.set m (j, .off)⟩))
          fun x x' w => ⟨rfl, rel x x' _ _ rfl nofun nofun⟩
theorem serve_under (new) (p : Under ρ (marked W₀ lab σ) σ C.L α) (t) :
    p.serve (Hop.under Nothing (pHost C S new)) t = second (p.serve (hb C S new) t) :=
  (congrArg (p.serve · t) (funext₂ fun c _ => by rcases c with c | e; exacts [rfl, e.elim])).trans (Hop.via_serve ..).symm
theorem fixed_second (G : (z : _root_.Empty ⊕ Ground) → Two Nothing (GroundAns C) z) (p : Prog Ground (GroundAns C) α) :
    fixed G (second p) = fixed (fun z => G (.inr z)) p := Sim.fixed_via (fun _ => rfl) p
end Token
open Rime.Shake.Identity.Token in
theorem tokens : Plan.Tokens := fun ρ _ W₀ VK σ lab w S _ _ _ use i A => by
  have : ∀ z, Countable (Two Nothing (GroundAns (code w)) z) := fun | .inl e => e.elim | .inr z => Forge.ground_countable _ z
  rw [probe_eq, probe_eq, comp_on, comp_on]
  refine on_le (V := Two Nothing (GroundAns (code w))) (σ := Notes ρ (marked W₀ lab σ) σ × St W₀ lab σ)
    (τ := Notes ρ (marked W₀ lab σ) σ × St W₀ lab σ) _ (fun _ a b => Identity.Token.Rel a.1 a.2 b.1 b.2) (fun G F F' e => ?_)
    (fun G x s t F F' r e => ?_) (fun G a s t r => ?_) A
  · refine (cp_same (P := fun y : Model.Keys ρ (marked W₀ lab σ) × St W₀ lab σ => y.2.now.1.runs = []) (p := second (pFirst _ S))
      (Keygen.leaves_via _ fun xi => leaves_bind (p := hashes _ _) (leaves_true _) fun _ _ => rfl)).bind
      (S := fun a b : _ × Notes ρ (marked W₀ lab σ) σ × St W₀ lab σ => a.1 = b.1 ∧ Identity.Token.Rel a.2.1 a.2.2 b.2.1 b.2.2) ?_ F F'
      fun a b u => (show a = (b.1, a.2) from Prod.ext u.1 rfl) ▸ e _ _ _ u.2
    rintro y _ ⟨rfl, n⟩
    have : Identity.Token.Side ([] : Stages ρ.n σ) y.2.now := fun m z a => by simp [markAt, n] at a
    exact cp_pure ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, this, this⟩
  · have one : Cp (fun z => G (.inr z)) Identity.Token.Out (((marker (code w) S).host x s.1).serve (hb _ S false) s.2)
        (((marker (code w) S).host x t.1).serve (hb _ S true) t.2) := by
      rcases x with z | y
      · exact cp_both (call (Sum.inl z)) fun _ => cp_pure ⟨rfl, r⟩
      · exact cp_relay y r
    refine ((one.of_eq ((congrArg _ (serve_under ..)).trans (fixed_second ..)) ((congrArg _ (serve_under ..)).trans (fixed_second ..))).map
      (S := fun a b => a.1 = b.1 ∧ Identity.Token.Rel a.2.1 a.2.2 b.2.1 b.2.2) fun _ _ u => u) F F'
      fun a b u => (show a = (b.1, a.2) from Prod.ext u.1 rfl) ▸ e _ _ _ u.2
  · have one : Cp (fun z => G (.inr z)) (fun a b => a.1 = b.1 ∧ a.2 = s.2 ∧ b.2 = t.2)
        (((marker (code w) S).last a s.1).serve (hb _ S false) s.2) (((marker (code w) S).last a t.1).serve (hb _ S true) t.2) := by
      obtain ⟨⟨vk, p, l⟩, u⟩ := s; obtain ⟨⟨vk', p', l'⟩, u'⟩ := t
      obtain rfl : p = p' := r.params
      cases p with
      | none => exact cp_pure ⟨rfl, rfl, rfl⟩
      | some p => exact (congrArg₂ _ (serve_hashed ..) (serve_hashed ..)).mpr (cp_both _ fun _ => cp_pure ⟨rfl, rfl, rfl⟩)
    refine ((one.of_eq ((congrArg _ (serve_under ..)).trans (fixed_second ..))
      ((congrArg _ (serve_under ..)).trans (fixed_second ..))).bind fun y y' u => ?_).le
    rw [u.1, u.2.1, u.2.2]
    exact (cp_found i y'.1 r.up r.low).of_eq (fixed_second ..) (fixed_second ..)
end Rime.Shake.Identity
