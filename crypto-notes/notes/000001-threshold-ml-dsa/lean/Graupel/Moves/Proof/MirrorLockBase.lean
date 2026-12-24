import Graupel.Moves.Proof.MirrorFrame
import Graupel.Moves.Proof.MirrorVaultClean
/-! # Across resharing: one program under two hosts, call by call, and the reads of a store on both sides -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Graupel.Falls
open Graupel.Reshare.Moves.Wide (Memory)

/-! ## Programs -/
section
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- The program draws nothing, and each of its calls meets P. -/
def Every (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => P x ∧ ∀ y, Every P (k y)
variable {P : Q → Prop}
theorem every_pure (a : α) : Every P (pure a : Prog Q R α) := trivial
theorem every_call {x : Q} (h : P x) : Every P (call x : Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem every_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Every P p) (h' : ∀ a, Every P (f a)) : Every P (p >>= f) := by
  show Every P (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem every_map {p : Prog Q R α} (f : α → β) (h : Every P p) : Every P (f <$> p) := every_bind h fun _ => trivial
theorem every_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Every P (f i)) : Every P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact every_bind (h 0) fun _ => every_bind (ih fun i => h i.succ) fun _ => trivial
theorem every_ite {c : Prop} [Decidable c] {p q : Prog Q R α} (h : c → Every P p) (h' : ¬ c → Every P q) : Every P (ite c p q) := by
  split_ifs with e; exacts [h e, h' e]
theorem every_via {P' : Q' → Prop} {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Every P p) (h' : ∀ x, P x → Every P' (r x)) :
    Every P' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h
  | ask z k ih => exact every_bind (f := fun y => (k y).via r) (h' z h.1) fun y => ih y (h.2 y)
theorem every_of_noDraw {p : Prog Q R α} (h : NoDraw p) : Every (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h
  | ask z k ih => exact ⟨trivial, fun y => ih y (h y)⟩
theorem Every.fed {p : Prog Q R α} (h : Every P p) (z : Seed) : fed z p = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih => exact congrArg _ (funext fun y => ih y (h.2 y))
/-- A host that runs over another one. -/
def nest (H : (y : Q') → τ → R' y × τ) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ × τ) : R x × σ × τ :=
  let r := go H (g x s.1) s.2; (r.1.1, r.1.2, r.2)
theorem go_serve (H : (y : Q') → τ → R' y × τ) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s t) :
    go H (p.serve g s) t = let r := go (nest H g) p (s, t); ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw p k ih => exact ih ..
  | ask x k ih => exact (go_bind H (g x s) _ t).trans (ih ..)
theorem eval_serve (T : (y : Q') → R' y) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s) :
    eval T (p.serve g s) = go (fun x s => eval T (g x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact ih ..
  | ask x k ih => exact (eval_bind T (g x s) _).trans (ih ..)
variable {h : (x : Q) → σ → R x × σ} {h' : (x : Q) → τ → R x × τ}
theorem go_keeps {I : σ → Prop} (step : ∀ x s, P x → I s → I (h x s).2) {p : Prog Q R α} (e : Every P p) : ∀ s, I s → I (go h p s).2 := by
  induction p with
  | ret a => exact fun _ => id
  | draw p k ih => exact e.elim
  | ask x k ih => exact fun s u => ih _ (e.2 _) _ (step x s e.1 u)
theorem go_back {Top : σ → Prop} (back : ∀ x s, Top (h x s).2 → Top s) (p : Prog Q R α) : ∀ s, Top (go h p s).2 → Top s := by
  induction p with
  | ret a => exact fun _ => id
  | draw p k ih => exact ih _
  | ask x k ih => exact fun s u => back x s (ih _ _ u)
/-- Two hosts give the same answers and keep a relation, as long as the first one stays under Top. -/
theorem go_lock (Rel : σ → τ → Prop) {Top : σ → Prop} (back : ∀ x s, Top (h x s).2 → Top s)
    (step : ∀ x s t, P x → Rel s t → Top (h x s).2 → (h' x t).1 = (h x s).1 ∧ Rel (h x s).2 (h' x t).2) {p : Prog Q R α} (e : Every P p) :
    ∀ s t, Rel s t → Top (go h p s).2 → (go h' p t).1 = (go h p s).1 ∧ Rel (go h p s).2 (go h' p t).2 := by
  induction p with
  | ret a => exact fun _ _ r _ => ⟨rfl, r⟩
  | draw p k ih => exact e.elim
  | ask x k ih =>
    intro s t r u
    obtain ⟨a, b⟩ := step x s t e.1 r (go_back back _ _ u)
    show (go h' (k (h' x t).1) _).1 = _ ∧ Rel _ (go h' (k (h' x t).1) _).2
    rw [a]; exact ih _ (e.2 _) _ _ b u
end

/-! ## The reads of a store -/
variable {E : Evaluator} {L : Line} {kem : Kem}
/-- The data of a step: the committees of the key, the last ledger and trace, the attempts, the streams that wait, and the
machine with the keys that it read and its mark. -/
structure Scene (G : World E L kem) where
  (Cov : L.Place → Prop) (led : List (Mark L kem.CT)) (tr : Trace E L) (A : Set (Digest × Attempt))
  (wait : Label L kem.CT → Digest → Number → Number → Prop) (i : Seat L) (ek : Seat L → kem.EK) (mark : Bool)
/-- A read of x under the hidden name h stays in the stores' own tables. -/
def Quiet (Cov : L.Place → Prop) (v : Vault L kem) (h : Label L kem.CT) (x : PrfIn kem.CT) : Prop :=
  (∀ s o, h = .coin s o → ¬ Twofold x → v.Outer o ∨ Cov s.1 ∧ (∀ y, x ≠ .base y) ∧ ∀ me f w, x ≠ .draw me f .blinds w) ∧
  (∀ c o a b y, h = .pair c o a b → x = .base y → v.Outer o) ∧ ∀ rid lo hi pad, x = .point rid lo hi pad → v.inner rid = some false
/-- The place of such a value. -/
def ownAt (h : Label L kem.CT) : (x : PrfIn kem.CT) → (z : Own L kem.CT) ×' z.Ans = x.Ans
  | .coinKey a b => match h with | .hk s => ⟨.inr s, rfl⟩ | h => ⟨.inl (.inr h, .coinKey a b), rfl⟩
  | x => ⟨.inl (.inr h, x), rfl⟩
theorem not_inner {v : Vault L kem} {o} (h : v.Outer o) : ¬ v.Inner o := fun u => by
  obtain ⟨d, a, b⟩ := h; exact nomatch (u d a).symm.trans b
theorem secret_quiet {Z : Type} {V : Z → Type} {Cov} {v : Vault L kem} {h x} (q : Quiet Cov v h x) (base deal)
    (own : (z : Own L kem.CT) → Prog Z V z.Ans) (k) : secret base deal own v h k x = (ownAt h x).2 ▸ own (ownAt h x).1 := by
  have n {rid} (e : v.inner rid = some false) : ¬ v.Inner (some rid) := not_inner ⟨rid, rfl, e⟩
  cases x with
  | base y =>
    cases h <;> try rfl
    · exact if_neg (not_inner ((q.1 _ _ rfl id).resolve_right fun u => u.2.1 y rfl))
    · exact if_neg (not_inner (q.2.1 _ _ _ _ _ rfl rfl))
  | point rid lo hi pad => cases h <;> exact if_neg (n (q.2.2 _ _ _ _ rfl))
  | draw me f d w =>
    cases d <;> cases h <;> try rfl
    exact if_neg fun u => not_inner ((q.1 _ _ rfl id).resolve_right fun u => u.2.2 _ _ _ rfl) u.1
  | _ => cases h <;> rfl
theorem Quiet.twin {Cov} {v v' : Vault L kem} (e : v'.inner = v.inner) {h x} (q : Quiet Cov v h x) : Quiet Cov v' h x := by
  simpa only [Quiet, Vault.Outer, e] using q
/-- Both stores note one event. -/
theorem _root_.Graupel.Reshare.Moves.Vault.Same.note {v v' : Vault L kem} (t : v.Same v') (e) : (v.note e).Same (v'.note e) := by
  refine ⟨{ t.toTwin with got := fun s c => ?_ }, fun h k x u => ?_, fun h k x u => ?_⟩
  · have := t.got s c
    simp only [Vault.label, Vault.note, List.findSome?_cons] at this ⊢
    rw [this]
  · rcases List.mem_cons.1 u with u | u
    · exact ⟨x, rfl, u ▸ List.mem_cons_self⟩
    · exact (t.covers h k x u).imp fun _ a => ⟨a.1, List.mem_cons_of_mem _ a.2⟩
  · exact List.mem_cons.2 ((List.mem_cons.1 u).imp_right (t.back h k x))
namespace Scene
variable {G : World E L kem} (X : Scene G)
structure Set : Prop where (tools : Tools) (alive : X.tr.Alive G.F G.pick) (clean : Clean X.led)
theorem Set.apart {X : Scene G} (c : X.Set) : G.Apart X.tr.hashed := ⟨c.alive.1, c.alive.2.2⟩
/-- The relation between the stores on the left and the stores with the state below on the right. -/
structure Hold (v v' : Vault L kem) (m : Memory E L) (b : Base L) : Prop where
  (same : v.Same v') (tie : G.Tie X.Cov X.led X.tr.hashed X.wait v' m b) (low : G.Low X.tr.hashed X.A v'.claimed m b)
  (tidy : World.Tidy m) (calm : m.falling = none) (honest : X.i ∉ v.fallen)
variable {X} {v v' : Vault L kem} {m : Memory E L} {b : Base L}
theorem Hold.note (h : X.Hold v v' m b) (e : Event L kem.CT)
    (new : ∀ g k x, e = .used g k x true → Quiet X.Cov v g x ∨ (∃ rid lo hi pad, x = .point rid lo hi pad ∧ X.wait g rid lo hi ∧ v.Hidden g)) :
    X.Hold (v.note e) (v'.note e) m b := by
  have q {g k x} (u : .used g k x true ∈ (v'.note e).log) : .used g k x true ∈ v'.log ∨ Quiet X.Cov v' g x ∨
      ∃ rid lo hi pad, x = .point rid lo hi pad ∧ X.wait g rid lo hi ∧ v'.Hidden g :=
    (List.mem_cons.1 u).symm.imp_right fun a => (new g k x a.symm).imp (.twin h.same.inner)
      fun ⟨_, _, _, _, a, c, d⟩ => ⟨_, _, _, _, a, c, h.same.hidden ▸ d⟩
  refine ⟨h.same.note e, { h.tie with coin := fun s o k x n u => ?_, pair := fun c o i j k y u => ?_, point := fun g k rid lo hi pad u => ?_ },
    h.low.mono (List.Subset.refl _) Set.Subset.rfl fun _ ⟨g, k, u⟩ => ⟨g, k, List.mem_cons_of_mem _ u⟩, h.tidy, h.calm, h.honest⟩
  · rcases q u with u | u | ⟨_, _, _, _, rfl, -⟩
    exacts [h.tie.coin s o k x n u, (u.1 s o rfl n).imp_right fun a => ⟨a.1, fun y e => (a.2.1 y e).elim⟩, (n trivial).elim]
  · rcases q u with u | u | ⟨_, _, _, _, ⟨⟩, -⟩
    exacts [h.tie.pair c o i j k y u, .inl (u.2.1 _ _ _ _ _ rfl rfl)]
  · rcases q u with u | u | ⟨_, _, _, _, ⟨⟩, u⟩
    exacts [h.tie.point g k rid lo hi pad u, .inl (u.2.2 _ _ _ _ rfl), .inr (.inl u)]
theorem Hold.gate (h : X.Hold v v' m b) {γ} (low : G.Low X.tr.hashed X.A v'.claimed m { b with gate := γ }) :
    X.Hold v v' m { b with gate := γ } := { h with low := low, tie := { h.tie with } }
/-- A call of the PRF on both sides. -/
theorem Hold.ask (c : X.Set) (h : X.Hold v v' m b) (top : ∀ e ∈ v.log, .event e ∈ X.led) (k x) :
    eval G.D.spot (v.ask (tabled call) k x) = (G.D.known v k x, v.note (.asked k x)) ∧
    ∃ γ, go G.reply (v'.ask relayed k x) (m, b) = ((G.D.known v k x, v'.note (.asked k x)), m, { b with gate := γ }) ∧
      X.Hold (v.note (.asked k x)) (v'.note (.asked k x)) m { b with gate := γ } := by
  obtain ⟨γ, a1, a2⟩ := c.tools.asks E L kem G _ _ _ _ _ v v' m b k x c.apart c.clean top h.same h.tie h.low h.tidy h.calm
  refine ⟨?_, γ, a1, (h.gate a2).note _ nofun⟩
  unfold Vault.ask Data.known; rw [eval_map]; cases v.shown k x <;> rfl
variable (X)
/-- The needs of the store on the left and on the right. -/
def need (x : Need L kem.CT) (v : Vault L kem) : x.Ans × Vault L kem := eval G.D.spot (supply (tabled call) X.i X.ek x v)
def need' := nest G.reply (supply (relayed (E := E)) X.i X.ek)
theorem need_log (x v) : v.log <:+ (X.need x v).2.log ∧ (X.need x v).2 = { v with log := (X.need x v).2.log } := by
  have ask (v : Vault L kem) (k x) : (eval G.D.spot (v.ask (tabled call) k x)).2 = v.note (.asked k x) := by
    unfold Vault.ask; rw [eval_map]
  cases x with
  | prf u k x =>
    simp only [need, supply, Vault.read]; split
    · split_ifs <;> simp only [eval_map, Prod.map, ask, id]
      exacts [⟨List.suffix_rfl, trivial⟩, ⟨List.suffix_cons .., rfl⟩, ⟨(List.suffix_cons ..).trans (List.suffix_cons ..), rfl⟩]
    · simp only [eval_map, Prod.map, ask, id]; exact ⟨List.suffix_cons .., rfl⟩
  | wrap d u => exact ⟨List.suffix_cons .., rfl⟩
  | unwrap c => exact ⟨List.suffix_rfl, rfl⟩
variable {X}
theorem Hold.need (c : X.Set) (h : X.Hold v v' m b) (x) (top : ∀ e ∈ (X.need x v).2.log, .event e ∈ X.led)
    (quiet : ∀ u k y, x = .prf u k y → ∀ g ∈ v.label X.i u, Quiet X.Cov v g y) : ∃ w γ,
    X.need' x (v', m, b) = ((X.need x v).1, w, m, { b with gate := γ }) ∧ X.Hold (X.need x v).2 w m { b with gate := γ } := by
  cases x with
  | prf u k x =>
    simp only [Scene.need, need', nest, supply, Vault.read, h.same.label, h.same.hidden] at top ⊢
    cases e : v.label X.i u with
    | none =>
      obtain ⟨a1, γ, a2, a3⟩ := h.ask c (fun y q => top y (by
        rw [e]; exact (X.need_log (.prf u k x) v).1.subset q |> fun r => by simpa only [Scene.need, supply, Vault.read, e] using r)) k x
      exact ⟨v'.note (.asked k x), γ, by simp only [go_map, eval_map, a1, a2, Prod.map, id], by simpa only [eval_map, a1, Prod.map, id] using a3⟩
    | some g =>
      have q := quiet u k x rfl g e
      simp only [e] at top ⊢
      by_cases hid : v.Hidden g
      · simp only [if_pos hid, go_map, eval_map, tabled, relayed, means, secret_quiet q, secret_quiet (q.twin h.same.inner)]
        refine ⟨_, b.gate, Prod.ext ?_ (Prod.ext rfl ?_), ?_⟩
        · cases x <;> first | rfl | (cases g <;> rfl)
        · cases x <;> first | rfl | (cases g <;> rfl)
        · split_ifs; exacts [h, h.note _ fun _ _ _ a => by cases a; exact .inl q]
      · have n := h.note (.used g k x false) nofun
        simp only [if_neg hid] at top ⊢
        obtain ⟨a1, γ, a2, a3⟩ := n.ask c (fun y q => top y (by
          simp only [Vault.ask, eval_map, Prod.map, id]; exact List.mem_cons_of_mem _ q)) k x
        exact ⟨Vault.note _ (.asked k x), γ, by simp only [go_map, eval_map, a1, a2, Prod.map, id]; rfl, by simpa only [eval_map, a1, Prod.map, id] using a3⟩
  | wrap d u =>
    refine ⟨_, b.gate, ?_, h.note _ nofun⟩
    simp only [Scene.need, need', nest, supply, h.same.fallen, h.same.keys]; rfl
  | unwrap d => exact ⟨v', b.gate, by simp only [Scene.need, need', nest, supply, relayed, means, h.same.ring]; rfl, h⟩
end Scene
end Graupel.Reshare.Moves.Mirror
