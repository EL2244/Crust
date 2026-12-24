import Common.Channels.Quantum.Statement
import Common.Hops.Proof.Basic
import Common.Tools.Calls
import Common.Tools.Prog
/-! # What the simulator's code calls, and the size of the sets at which it holds commitments -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Hop

section
variable {Q Q' β γ σ ι : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {T : β → Prop} {p : Prog Q R β}
theorem calls_mapM {f : ι → Prog Q R β} {k : ℕ} (h : ∀ x, (f x).Calls o k) : ∀ l : List ι, (l.mapM f).Calls o (k * l.length)
  | [] => trivial
  | x :: l => by
    rw [List.mapM_cons]
    exact (h x).bind_le (fun _ => (calls_mapM h l).bind_le (fun _ => .pure _ 0) le_rfl) (by simp [Nat.mul_succ, add_comm])
theorem calls_leaves {f : β → Prog Q R γ} {m n : ℕ} (hp : p.Calls o m) (hl : Leaves T p) (hf : ∀ a, T a → (f a).Calls o n) :
    (p >>= f).Calls o (m + n) := by
  induction p generalizing m with
  | ret a => exact (hf a hl).mono (Nat.le_add_left _ _)
  | draw d k ih => exact fun b => ih b (hp b) (hl b)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), fun r => (ih r (hp.2 r) (hl r)).mono (by have := hp.1; omega)⟩
theorem leaves_serve {B : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (keep : ∀ x s, B s → Leaves (fun r => B r.2) (h x s)) (hp : Leaves T p) {s : σ} (hs : B s) :
    Leaves (fun r => T r.1 ∧ B r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨hp, hs⟩
  | draw d k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact leaves_bind (keep x s hs) fun r hr => ih r.1 (hp r.1) hr
theorem leaves_via {g : (x : Q) → Prog Q' R' (R x)} (hp : Leaves T p) : Leaves T (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (hp r)
theorem leaves_mapped {T' : γ → Prop} {f : β → γ} (hp : Leaves T p) (h : ∀ a, T a → T' (f a)) : Leaves T' (f <$> p) :=
  leaves_bind hp h
end
variable {τ : Types} [LinearOrder τ.Id] {β : Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}

/-! ## The parties' code -/
/-- Marks the calls of `G`. -/
def isG : Γ.Prim → Bool | .G .. => true | _ => false
omit [LinearOrder τ.Id] in
theorem stream_free (j x) : (stream j x : Γ.Code _).Calls isG 0 := ⟨le_rfl, fun _ => trivial⟩
theorem zeroShare_free {M : Type} [AddCommGroup M] (i) (read : Γ.Stream → M) (l v S) : (zeroShare i read l v S).Calls isG 0 :=
  (calls_mapM (fun _ => (stream_free ..).map) _).map.mono (Nat.zero_mul _).le
theorem tagsTo_free (i l v S) : (tagsTo i l v S : Γ.Code _).Calls isG 0 :=
  (calls_mapM (fun _ => (stream_free ..).map) _).mono (Nat.zero_mul _).le
theorem tagged_free (i l v tags) : (tagged i l v tags : Γ.Code _).Calls isG 0 :=
  (calls_mapM (fun _ => (stream_free ..).map) _).map.mono (Nat.zero_mul _).le
theorem hear_free (i) (l : Γ.Local) (a L tags) : (Suite.hear i l (.commitments a L tags)).Calls isG 0 := by
  simp only [Suite.hear]
  split
  · split_ifs
    exacts [trivial, (tagged_free ..).bind_le (fun _ => .pure _ 0) le_rfl]
  · trivial
/-- A party tests at most `N` openings, by one call each. -/
theorem hear_calls (i) (l : Γ.Local) (e) : (Suite.hear i l e).Calls isG ρ.N := by
  cases e with
  | none => trivial
  | commitments a L tags => exact (hear_free ..).mono (Nat.zero_le _)
  | openings a r tags =>
    simp only [Suite.hear]
    split
    · rename_i h L basis
      have small : #a.2 ≤ ρ.N := by
        unfold Local.basis at basis
        split_ifs at basis with big
        exact (card_le_card subset_union_left).trans (not_lt.1 big)
      split_ifs
      · trivial
      · refine (tagged_free ..).bind_le (fun _ => (calls_mapM (k := 1) (fun j => ?_) _).bind_le (fun _ => .pure _ 0) le_rfl)
          (by simpa using small)
        exact .map ⟨le_rfl, fun _ => trivial⟩
    · trivial
  | passed a tags past =>
    simp only [Suite.hear]
    split_ifs
    exacts [trivial, (tagged_free ..).map.mono (Nat.zero_le _)]
/-- The tests keep a party's own commitments, and a list of commitments passes only where the party has one. -/
theorem hear_own (i) (l : Γ.Local) (e) : Leaves (fun r => r.2.own = l.own ∧
    ∀ a L tags, e = .commitments a L tags → r.1 → (l.own a).isSome) (Suite.hear i l e) := by
  cases e <;> simp only [Suite.hear]
  · exact ⟨rfl, fun _ _ _ _ h => h.elim⟩
  · split
    · rename_i own
      split_ifs
      · exact ⟨rfl, fun _ _ _ _ h => h.elim⟩
      · exact leaves_bind (leaves_true _) fun _ _ => ⟨rfl, fun _ _ _ e _ => by cases e; simp [own]⟩
    · exact ⟨rfl, fun _ _ _ _ h => h.elim⟩
  · split
    · split_ifs
      · exact ⟨rfl, fun _ _ _ _ h => h.elim⟩
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨rfl, fun _ _ _ e => nomatch e⟩
    · exact ⟨rfl, fun _ _ _ _ h => h.elim⟩
  · split_ifs
    · exact ⟨rfl, fun _ _ _ _ h => h.elim⟩
    · exact leaves_map _ fun _ => ⟨rfl, fun _ _ _ e => nomatch e⟩
theorem after_own {V D : Type} (i) (l : Γ.Local) (n e) (x : Act ρ V D) : (l.after i n e x).own = l.own := by
  unfold Local.after
  repeat' split
  all_goals rfl

/-! ## The simulator's tables -/
theorem lookup_free {Q X Y : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (o : Q → Bool) (T : X → Option Y) (x : X) :
    (lookup T x : Prog Q R _).Calls o 0 := by
  unfold lookup
  split
  exacts [trivial, fun _ => trivial]
omit [LinearOrder τ.Id] in
theorem gOf_plain (w : ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com) (x) : (gOf w x).Calls (fun _ => true) 2 := by
  unfold gOf
  split
  exacts [trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
omit [LinearOrder τ.Id] in
theorem priv_calls {p : Prog (Priv Γ) Priv.Ans β} {m : ℕ} (h : p.Calls (fun _ => true) m) :
    (priv p : SimProg ρ Γ β).Calls Sum.isRight m :=
  one_mul m ▸ Prog.Calls.via (k := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
omit [LinearOrder τ.Id] in
theorem priv_blind (p : Prog (Priv Γ) Priv.Ans β) : (priv p : SimProg ρ Γ β).Calls Sum.isLeft 0 :=
  Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
theorem prim_calls (c) (y : Γ.Prim) (s : QSim Γ) : (s.prim c y).Calls Sum.isRight (2 * (isG y).toNat) := by
  cases y <;> simp only [QSim.prim]
  · split
    · split_ifs
      exacts [trivial, trivial, (lookup_free ..).map]
    · trivial
  · exact (priv_calls (gOf_plain ..)).map
  · trivial
theorem prim_blind (c) (y : Γ.Prim) (s : QSim Γ) : (s.prim c y).Calls Sum.isLeft 0 := by
  cases y <;> simp only [QSim.prim]
  · split
    · split_ifs
      exacts [trivial, trivial, (lookup_free ..).map]
    · trivial
  · exact (priv_blind _).map
  · trivial
theorem prim_loc (c) (y : Γ.Prim) (s : QSim Γ) : Leaves (fun r => r.2.loc = s.loc) (s.prim c y) := by
  cases y <;> simp only [QSim.prim]
  · split
    · split_ifs
      exacts [rfl, rfl, leaves_map _ fun _ => rfl]
    · rfl
  · exact leaves_map _ fun _ => rfl
  · rfl
variable (s : QSim Γ)
theorem run_calls (c) {p : Γ.Code β} {m : ℕ} (h : p.Calls isG m) : (s.run c p).Calls Sum.isRight (2 * m) :=
  .serve (prim_calls c) h s
theorem run_blind (c) (p : Γ.Code β) : (s.run c p).Calls Sum.isLeft 0 :=
  Prog.Calls.serve (k := 0) (fun y s => prim_blind c y s) (.none p 0) s
theorem run_loc (c) {T : β → Prop} {p : Γ.Code β} (h : Leaves T p) : Leaves (fun r => T r.1 ∧ r.2.loc = s.loc) (s.run c p) :=
  leaves_serve (B := fun t : QSim Γ => t.loc = s.loc) (fun y t e => e ▸ prim_loc c y t) h rfl
end Common.Channels.Quantum
