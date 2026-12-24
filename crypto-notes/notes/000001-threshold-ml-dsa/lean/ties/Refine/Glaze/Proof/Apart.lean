import Refine.Glaze.Statement.Apart
import Refine.Glaze.Proof.Retry
/-! # The samplers read forward, between two places -/
noncomputable section
namespace Refine.Glaze
open Rust Classical
open Common (Bytes)
open Mldsa (read)
variable {α β : Type}

theorem read_congr {f f' : Flow} {i n a b : ℕ} (h : ∀ x, a ≤ x → x < b → f' x = f x) (h1 : a ≤ i) (h2 : i + n ≤ b) :
    read f' i n = read f i n := congrArg List.ofFn (funext fun j => h _ (by omega) (by have := j.isLt; omega))

namespace Local
theorem kept (w : ℕ) (keep : Bytes → Option α) : Local (firstKept w keep) := by
  intro f i x j e
  unfold firstKept at e
  split at e
  swap; · cases e
  rename_i h
  obtain ⟨e1, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨by omega, fun f' hf => ?_⟩
  have r (t : ℕ) (ht : t ≤ Nat.find h) : read f' (i + w * t) w = read f (i + w * t) w :=
    read_congr hf (by omega) (by have := Nat.mul_le_mul_left w ht; rw [Nat.mul_add_one]; omega)
  have h' : ∃ t, (keep (read f' (i + w * t) w)).isSome := ⟨_, by rw [r _ le_rfl]; exact Nat.find_spec h⟩
  have z : Nat.find h' = Nat.find h := (Nat.find_eq_iff h').2
    ⟨by rw [r _ le_rfl]; exact Nat.find_spec h, fun n hn => by rw [r n hn.le]; exact Nat.find_min h hn⟩
  rw [firstKept, dif_pos h', ← e1]
  simp only [z, r _ le_rfl]
theorem ret (a : α) : Local fun _ i => some (a, i) := fun _ _ _ _ e => by cases e; exact ⟨le_rfl, fun _ _ => rfl⟩
theorem bind {d : Flow → ℕ → Option (α × ℕ)} {k : α → Flow → ℕ → Option (β × ℕ)} (h1 : Local d) (h2 : ∀ a, Local (k a)) :
    Local fun f i => (d f i).bind fun y => k y.1 f y.2 := by
  intro f i x j e
  obtain ⟨⟨a, m⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨l1, c1⟩ := h1 _ _ _ _ e1
  obtain ⟨l2, c2⟩ := h2 _ _ _ _ _ e2
  dsimp only at l2 c2
  refine ⟨by omega, fun f' hf => ?_⟩
  simp only [c1 f' fun n a b => hf n a (by omega), Option.bind_some]
  exact c2 f' fun n a b => hf n (by omega) b
theorem map {d : Flow → ℕ → Option (α × ℕ)} (h : Local d) (g : α → β) : Local fun f i => (d f i).map fun y => (g y.1, y.2) := by
  have := h.bind fun a => ret (g a)
  simpa only [Option.map_eq_bind, Function.comp_def] using this
theorem bytes (n : ℕ) (g : Bytes → α) : Local fun f i => some (g (read f i n), i + n) := fun f i _ _ e => by
  cases e
  exact ⟨by omega, fun f' hf => by dsimp only; rw [read_congr hf le_rfl le_rfl]⟩
theorem many {d : Flow → ℕ → Option (α × ℕ)} (h : Local d) : ∀ n, Local fun f i => draws (d f) n i
  | 0 => ret []
  | n + 1 => (many h n).bind fun xs => h.bind fun x => ret (xs ++ [x])
theorem fold {γ : Type} {d : γ → Flow → ℕ → Option (α × ℕ)} (h : ∀ c, Local (d c)) : ∀ (l : List γ) (a : List α),
    Local fun f i => l.foldlM (fun (p : List α × ℕ) x => (d x f p.2).map fun y => (p.1 ++ [y.1], y.2)) (a, i)
  | [], a => ret a
  | c :: l, a => ((h c).map (a ++ [·])).bind fun b => fold h l b
theorem tries {d : Flow → ℕ → Option (α × ℕ)} (h : Local d) : ∀ n, Local fun f i => tried (d f) n i >>= d f
  | 0 => h
  | n + 1 => by
    have := (tries h n).bind fun _ => h
    simpa only [tried, Option.bind_eq_bind, Option.bind_map, Function.comp_def] using this
theorem again {d : Flow → ℕ → Option (α × ℕ)} (h : Local d) (keep : α → Prop) : Local fun f i => retry (d f) keep i := by
  intro f i x j e
  have key : ∀ n i, tried (d f) n i >>= d f = some (x, j) → keep x → (∀ m < n, ¬ ∃ y ∈ tried (d f) m i >>= d f, keep y.1) →
      i ≤ j ∧ ∀ f' : Flow, (∀ n, i ≤ n → n < j → f' n = f n) → retry (d f') keep i = some (x, j) := by
    intro n
    induction n with
    | zero =>
      intro i e k _
      obtain ⟨l, c⟩ := h f i x j (by simpa [tried] using e)
      exact ⟨l, fun f' hf => by rw [retry_eq, c f' hf, Option.bind_some, if_pos k]⟩
    | succ n ih =>
      intro i e k lo
      cases e' : d f i with
      | none => simp [tried_shift, e'] at e
      | some y =>
        have sh (n : ℕ) : tried (d f) (n + 1) i = tried (d f) n y.2 := by rw [tried_shift, e']; rfl
        obtain ⟨l, c⟩ := h f i y.1 y.2 e'
        obtain ⟨l', c'⟩ := ih y.2 (by rwa [sh] at e) k fun m hm => by rw [← sh]; exact lo (m + 1) (by omega)
        refine ⟨by omega, fun f' hf => ?_⟩
        rw [retry_eq, c f' fun n a b => hf n a (by omega), Option.bind_some,
          if_neg fun k' => lo 0 (by omega) ⟨y, by simp [tried, e'], k'⟩]
        exact c' f' fun n a b => hf n (by omega) b
  have k := (retry_mem e).1
  dsimp only at e
  unfold retry at e
  split at e
  · rename_i z
    exact key _ i e k fun m hm => Nat.find_min z hm
  · cases e
end Local

theorem apart : Apart := by
  have std : Local Normal.standard := Local.kept _ _
  refine ⟨?_, fun x s r => ?_,
    fun l k t A cell g => Local.again (d := fun f => Nonce.attempt t A cell g f) ?_ _, fun θ => std.map fun z => roundedUp (Score.inUnits θ z) 56⟩
  · have := (std.many 257).bind fun z => (Local.bytes 8 id).bind fun a => Local.bytes 8 fun b =>
      (⟨Sample.direction z, (Sample.direction z).map (roundedUp · 68), number a % 32, number b % 32⟩ : Fixed)
    intro f i x j e
    have eq (f : Flow) : Sample.fix f i = (draws (Normal.standard f) 257 i).bind fun y => some (⟨Sample.direction y.1,
        (Sample.direction y.1).map (roundedUp · 68), number (read f y.2 8) % 32, number (read f (y.2 + 8) 8) % 32⟩, y.2 + 8 + 8) := by
      unfold Sample.fix
      generalize draws (Normal.standard f) 257 i = o
      cases o <;> rfl
    rw [eq] at e
    exact (this f i x j e).imp id fun c f' hf => (eq f').trans (c f' hf)
  · have e (f : Flow) (i : ℕ) : read (fun n => (read f i 16)[n]!) 0 16 = read f i 16 :=
      List.ext_getElem (by simp [Mldsa.read]) fun n h1 h2 => by
        rw [← getElem!_pos (read f i 16) n h2]
        simp only [Mldsa.read, List.getElem_ofFn, zero_add]
    have k := Local.bytes 16 fun b => (Sample.latent x s r (fun n => b[n]!) 0).1
    simpa only [Sample.latent, Normal.radius, e] using k
  · have one (c) : Local fun f i => Nonce.roundOne f c i :=
      (Local.fold (d := Normal.round) (fun _ => Local.kept _ _) c.toList []).map fun p => Vector.ofFn fun j => p[j.val]!
    have d : Local fun f => Nonce.draw l k t f := by
      have two : Local (Nonce.draw₂ l k t) := Local.kept _ _
      have w : Local (Nonce.sample1 t.v₀) := Local.kept _ _
      unfold Nonce.draw
      by_cases c : t.v₀ = t.v₂
      · simp only [if_pos c]; exact two.bind fun n => Local.ret n
      · simp only [if_neg c]; exact two.bind fun n => w.map (n.set l)
    exact d.bind fun n => (Local.fold (d := fun c f i => Nonce.roundOne f c i) one (Nonce.centres l k t g n) []).bind fun y =>
      Local.ret (⟨y, (Nonce.image A y).map (· / cell)⟩ : Glaze.Nonce)

end Refine.Glaze
