import Graupel.LockHides.Proof.Lead
import Graupel.Proof.SignLockTool
import Graupel.Statement.Reductions.IdealSigner
open Common.Hop Graupel.Proof.Hops.Keygen
noncomputable section
namespace Graupel.Proof.Sign.Boxed
open Classical Function Graupel.Proof.Games Common Graupel.Proof.Hops.Keygen
open Graupel.Lock (Stage)
variable {Q Q' Z β γ ρ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {C : Caps} {pk : PK}

abbrev Stages := Name → Stage (Vec 5 Fq)
def Opens (C : Caps) (t : Tries β) (x : Open) (b : β) : Prop :=
  t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧ (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
def after (o : Option Held) : Stage (Vec 5 Fq) := o.elim .over fun h => .ready h.1 h.2.1 h.2.2
variable (c : Code R V β γ ρ σ) {t : Tries β} {x : Open} {b : β} (s : σ)
theorem serve_split (h : Opens C t x b) (m : x.m = none) : c.serve C pk (.use (.moment x)) (t, s) = (fun w => (some (w, none),
    { t with used := (x.no, x.k) :: t.used, stage := update t.stage x.τ .over }, s)) <$> c.split x b := by
  simp only [Code.serve, h.1, h.2.1, if_pos h.2.2, m]
theorem serve_opens (h : Opens C t x b) {m} (e : x.m = some m) : c.serve C pk (.use (.moment x)) (t, s) =
    digest (c.hash s) pk m >>= fun mu => (fun r => (some (r.1, r.2.1.map (·.2.1.v)), { t with
      used := (x.no, x.k) :: t.used, stage := update t.stage x.τ (after r.2.1), mus := mu :: t.mus }, r.2.2)) <$>
      c.opens x mu b s := by
  simp only [Code.serve, h.1, h.2.1, if_pos h.2.2, e]; rfl
theorem serve_late (h : ¬ ∃ b, Opens C t x b) : c.serve C pk (.use (.moment x)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
  split
  · exact if_neg fun k => h ⟨_, ‹_›, ‹_›, k⟩
  · rfl
theorem serve_ready {x : Close} {n a z} (h : t.stage x.τ = .ready n a z) : c.serve C pk (.use (.lock x)) (t, s) =
    (fun y => (some y, { t with stage := update t.stage x.τ .over }, s)) <$> c.closes x (n, a, z) := by
  simp only [Code.serve, h]
theorem serve_idle {x : Close} (h : ¬ ∃ n a z, t.stage x.τ = .ready n a z) :
    c.serve C pk (.use (.lock x)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
  split
  · exact (h ⟨_, _, _, ‹_›⟩).elim
  · rfl
theorem digest_via (hash : Bytes → Prog Q R Out) (m) : digest hash pk m = (digest call pk m).via hash := by
  simp only [digest, Hop.via_bind, Hops.Keygen.via_call, Hop.via_pure]
theorem verify_via (hash : Bytes → Prog Q R Out) (m g) : verify hash pk m g = (verify call pk m g).via hash := by
  simp only [verify, recompute, digest, Hop.via_bind, Hops.Keygen.via_call, Hop.via_pure]

structure Follows (C : Caps) (c : Code R V β γ ρ σ) (c' : Code R' V β γ ρ σ) (H : (y : Q) → τ → Prog Q' R' (R y × τ))
    (J : ℕ → Stages → τ → Prop) : Prop where
  ora : ∀ s z u, (c.ora s z).serve H u = (·, u) <$> c'.ora s z
  hash : ∀ s y u, (c.hash s y).serve H u = (·, u) <$> c'.hash s y
  more : ∀ x n s u, (c.more x n s).serve H u = (·, u) <$> c'.more x n s
  split : ∀ x b u, (c.split x b).serve H u = (·, u) <$> c'.split x b
  ended : ∀ n g u a, J n g u → g a = .new → J (n + 1) (update g a .over) u
  opens : ∀ n g u x mu b s, J n g u → g x.τ = .new → n < C.tries →
    Prod.fst <$> (c.opens x mu b s).serve H u = c'.opens x mu b s ∧
      Leaves (fun r => J (n + 1) (update g x.τ (after r.1.2.1)) r.2) ((c.opens x mu b s).serve H u)
  closes : ∀ n g u x e a z, J n g u → g x.τ = .ready e a z →
    Prod.fst <$> (c.closes x (e, a, z)).serve H u = c'.closes x (e, a, z) ∧
      Leaves (fun r => J n (update g x.τ .over) r.2) ((c.closes x (e, a, z)).serve H u)
theorem serve_map {δ ε : Type} (H : (y : Q) → τ → Prog Q' R' (R y × τ)) (f : δ → ε) (p : Prog Q R δ) (u : τ) :
    (f <$> p).serve H u = (fun r => (f r.1, r.2)) <$> p.serve H u := serve_bind' H p _ u
variable {c} {c' : Code R' V β γ ρ σ} {H : (y : Q) → τ → Prog Q' R' (R y × τ)} {J : ℕ → Stages → τ → Prop}
theorem Follows.serve (F : Follows C c c' H J) (x : Call Z γ) (s : Tries β × σ) (u : τ) (j : J s.1.used.length s.1.stage u) :
    Prod.fst <$> (c.serve C pk x s).serve H u = c'.serve C pk x s ∧
      Leaves (fun r => J r.1.2.1.used.length r.1.2.1.stage r.2) ((c.serve C pk x s).serve H u) := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | x
  · simp only [Code.serve, serve_map, F.ora, Functor.map_map]
    exact ⟨trivial, leaves_map _ fun _ => j⟩
  · simp only [Code.serve, serve_map, F.more, Functor.map_map]
    exact ⟨trivial, leaves_map _ fun r => by cases r <;> exact j⟩
  · by_cases h : ∃ b, Opens C t x b
    swap; · rw [serve_late _ _ h, serve_late _ _ h]; exact ⟨rfl, j⟩
    obtain ⟨b, h⟩ := h
    cases m : x.m with
    | none =>
      simp only [serve_split _ _ h m, serve_map, F.split, Functor.map_map]
      exact ⟨trivial, leaves_map _ fun _ => F.ended _ _ _ _ j h.2.1⟩
    | some m' =>
      have o mu := F.opens _ _ u x mu b s j h.2.1 h.2.2.2
      rw [serve_opens _ _ h m, serve_opens _ _ h m, serve_bind', digest_via (c.hash s), digest_via (c'.hash s),
        serve_kept fun y => F.hash s y u, bind_map_left, _root_.map_bind]
      refine ⟨congrArg _ (funext fun mu => ?_), leaves_bind (leaves_true _) fun mu _ => ?_⟩
      · rw [← (o mu).1, serve_map, Functor.map_map, Functor.map_map]
      · rw [serve_map]; exact leaves_fmap (o mu).2
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap; · rw [serve_idle _ _ h, serve_idle _ _ h]; exact ⟨rfl, j⟩
    obtain ⟨n, a, z, h⟩ := h
    have o := F.closes _ _ u x n a z j h
    rw [serve_ready _ _ h, serve_ready _ _ h, ← o.1, serve_map, Functor.map_map, Functor.map_map]
    exact ⟨rfl, leaves_fmap o.2⟩
theorem Follows.forges (F : Follows C c c' H J) (o : Output) (s : Tries β × σ) (u : τ) :
    (c.forges pk o s).serve H u = (·, u) <$> c'.forges pk o s := by
  cases o with
  | none => rfl
  | some f =>
    simp only [Code.forges, Option.elim, serve_bind', verify_via (c.hash _), verify_via (c'.hash _), digest_via (c.hash _),
      digest_via (c'.hash _), serve_kept fun y => F.hash s.2 y u, bind_map_left, _root_.map_bind]
    rfl

def waiting (g : Stages) : ℕ := {a | ∃ n e z, g a = .ready n e z}.ncard
theorem waiting_add (g : Stages) (a y) : waiting (update g a y) ≤ waiting g + 1 := by
  refine (Set.ncard_le_ncard (t := insert a _) (fun k hk => ?_) (Set.toFinite _)).trans (Set.ncard_insert_le ..)
  exact or_iff_not_imp_left.2 fun e => by simpa only [Set.mem_ofPred_eq, update_of_ne e] using hk
theorem waiting_ends {g : Stages} {a n e z} (h : g a = .ready n e z) : waiting (update g a .over) + 1 ≤ waiting g := by
  refine Set.ncard_lt_ncard ⟨fun k hk => ?_, fun k => ?_⟩ (Set.toFinite _)
  · by_cases i : k = a
    · exact ⟨_, _, _, i ▸ h⟩
    · simpa only [Set.mem_ofPred_eq, update_of_ne i] using hk
  · simpa using k (show a ∈ _ from ⟨_, _, _, h⟩)
variable {mark : Q → Bool} {d a w : ℕ}
def left (C : Caps) (d a w : ℕ) (t : Tries β) : ℕ :=
  (C.tries - t.used.length) * (2 * d + a + w) + waiting t.stage * w + 6 * d
theorem calls_digest {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls mark (hash y) d) (m) :
    Law.Calls mark (digest hash pk m) (2 * d) :=
  calls_le (h _) (fun _ => calls_add (h _) fun _ => calls_pure (n := 0) _) (by omega)
theorem calls_forges (h : ∀ s y, Law.Calls mark (c.hash s y) d) (o s) : Law.Calls mark (c.forges pk o s) (6 * d) := by
  cases o with
  | none => trivial
  | some f =>
    refine calls_le (n := 4 * d) (m := 2 * d) ?_ (fun _ => calls_add (calls_digest (h _) _) fun _ => calls_pure (n := 0) _) (by omega)
    exact calls_le (calls_add (calls_digest (h _) _) fun _ => calls_add (h _ _) fun _ => calls_pure (n := 0) _)
      (fun _ => calls_add (h _ _) fun _ => calls_pure (n := 0) _) (by omega)
theorem serve_left (hh : ∀ s y, Law.Calls mark (c.hash s y) d) (hm : ∀ x n s, Law.Calls mark (c.more x n s) 0)
    (hs : ∀ x b, Law.Calls mark (c.split x b) 0) (ho : ∀ x mu b s, Law.Calls mark (c.opens x mu b s) a)
    (hc : ∀ x h, Law.Calls mark (c.closes x h) w) (x : Call Z γ) (s : Tries β × σ) (k : ℕ) (hx : ¬ x.isOra)
    (l : left C d a w s.1 ≤ k) : Law.Spends mark (c.serve C pk x s) k fun r j => left C d a w r.2.1 ≤ j := by
  obtain ⟨t, s⟩ := s
  rcases x with z | x | x | x
  · exact (hx rfl).elim
  · exact Law.spends_map.2 (Law.spends_of_calls (hm ..) (Nat.zero_le _) fun r _ i => by cases r <;> exact l.trans i)
  · by_cases h : ∃ b, Opens C t x b
    swap; · rw [serve_late _ _ h]; exact l
    obtain ⟨b, h⟩ := h
    have step (y mus) : left C d a w { t with used := (x.no, x.k) :: t.used, stage := update t.stage x.τ y, mus := mus } +
        (2 * d + a) ≤ k := by
      have i := Nat.mul_le_mul_right w (waiting_add t.stage x.τ y)
      have e : C.tries - t.used.length = C.tries - (t.used.length + 1) + 1 := by have := h.2.2.2; omega
      simp only [left, List.length_cons, e, add_mul, one_mul] at l i ⊢
      omega
    cases m : x.m with
    | none =>
      rw [serve_split _ _ h m]
      exact Law.spends_map.2 (Law.spends_of_calls (hs ..) (Nat.zero_le _) fun _ _ i =>
        ((Nat.le_add_right ..).trans (step .over t.mus)).trans i)
    | some m' =>
      rw [serve_opens _ _ h m]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_left ..).trans (step .over []))
      refine ((spends_of (P := fun r => left C d a w r.2.1 ≤ j) (calls_add (calls_digest (hh s) _) fun _ =>
        Law.calls_map.2 (ho ..)) ?_).add j).imp fun r i ⟨_, u, v⟩ => by omega
      exact leaves_bind (leaves_true _) fun mu _ => leaves_map _ fun r =>
        Nat.le_of_add_le_add_right ((step (after r.2.1) (mu :: t.mus)).trans_eq (add_comm ..))
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap; · rw [serve_idle _ _ h]; exact l
    obtain ⟨n, e, z, h⟩ := h
    have i := Nat.mul_le_mul_right w (waiting_ends h)
    rw [serve_ready _ _ h]
    simp only [left, add_mul, one_mul] at l i
    exact Law.spends_map.2 (Law.spends_of_calls (hc ..) (by omega) fun _ _ u => by simp only [left]; omega)
theorem left_start : left C d a w (Tries.start : Tries β) = C.tries * (2 * d + a + w) + 6 * d := by
  simp [left, Tries.start, waiting]
end Graupel.Proof.Sign.Boxed
