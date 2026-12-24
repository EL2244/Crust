import SeedEngine.Specified.Proof.CipherSizedBase
import SeedEngine.Specified.Proof.CipherNames
/-! Each run holds the request of an input that has its name. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open SeedEngine.Setting (asks)
open Setup.Setting (Serves Gate Look)
open Keyed.Proof (Going Stepped Ends.bind Ends.seq Ends.map Ends.map' Ends.via Ends.mono)
open Common.Prog (Calls)
open Join JoinSets

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α : Type} {RB : B → Type}
  (X : E.Profile) (I : Intake E)

/-- Each run that goes on, and each run that has passed Join, has an input with its name under K and with its request. -/
def Owned (K : E.Name → E.Dg → Prop) (s : E.Real) : Prop :=
  (∀ i n L, Going (s.runs i n) L → ∃ x, K x L.view.rid ∧ X.parse x = some L.req) ∧
    ∀ i n y, s.joined i n = some y → ∃ x r, K x y.2 ∧ X.parse x = some r ∧ r.prog = y.1

variable {X} {K K' : E.Name → E.Dg → Prop} {s : E.Real}

theorem Owned.mono (h : Owned X K s) (e : ∀ x r, K x r → K' x r) : Owned X K' s :=
  ⟨fun i n L k => let ⟨x, a, b⟩ := h.1 i n L k; ⟨x, e _ _ a, b⟩, fun i n y k => let ⟨x, r, a, b⟩ := h.2 i n y k; ⟨x, r, e _ _ a, b⟩⟩

theorem Owned.first (t : E.Table) : Owned X K (.first t) := by
  refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩
  · rcases h with h | h <;> cases h
  · cases h

theorem Owned.step (hs : Owned X K s) {c : E.Call} (hc : c.starts = false) {β : Type} {r : β × E.Real} (h : Stepped X c s r) :
    Owned X K r.2 := by
  obtain ⟨ρ, h⟩ := h
  refine ⟨fun i n L e => ?_, fun i n y e => ?_⟩
  · rcases h.runs i n L e with ⟨L₀, k, e₁, e₂⟩ | ⟨x, priv, rfl, -⟩
    · exact e₁ ▸ e₂ ▸ hs.1 i n L₀ k
    · cases hc
  · rcases h.joined i n y e with k | ⟨L, k, rfl⟩
    · exact hs.2 i n y k
    · obtain ⟨x, a, b⟩ := hs.1 i n L k
      exact ⟨x, L.req, a, b, rfl⟩

theorem owned_aside (i n p y) (s : E.Real) (h : Owned X K s) : Common.Leaves (fun r => Owned X K r.2) (asks X (.aside i n p y) s) :=
  Ends.mono (Keyed.Proof.stepped_asks _ s) fun _ k => h.step rfl k

/-- A start is refused, or its input holds a request, it asks for the name first and it is taken. -/
theorem start_owned (i x priv) (hs : Owned X K s) : asks X (.start i x priv) s = pure (none, s) ∨
    (X.parse x).isSome ∧ ∃ q : E.Dg → E.Asking _, asks X (.start i x priv) s = .ask (.inl (.name x)) q ∧
      ∀ n, Common.Leaves (fun r => r.1.isSome ∧ Owned X (fun x' m => K x' m ∨ x' = x ∧ m = n) r.2) (q n) := by
  simp only [asks, Setting.engine]
  rcases hy : X.parse x with _ | y
  · exact .inl rfl
  · dsimp only
    split_ifs
    · refine .inr ⟨rfl, _, rfl, fun n => Ends.seq (Setting.reading i y.prog fun u => ∃ v, u = .join n i v) fun t =>
        ⟨rfl, fun j k L h => ?_, (hs.mono (K' := fun x' m => K x' m ∨ x' = x ∧ m = n) fun _ _ => Or.inl).2⟩⟩
      dsimp only at h
      rw [Keyed.Proof.put_apply] at h
      split_ifs at h
      · obtain rfl := Keyed.Proof.going_joining h
        exact ⟨x, .inr ⟨rfl, rfl⟩, hy⟩
      · exact (hs.mono (K' := fun x' m => K x' m ∨ x' = x ∧ m = n) fun _ _ => Or.inl).1 j k L h
    · exact .inl rfl

/-- A program reads a seed only under a name that an input with this program has. -/
theorem asks_owned (hs : Owned X K s) (c : E.Call) : (asks X c s).Calls (Sum.elim (fun _ => false) fun y =>
    ∃ n U, y.2.2 = .seed n U ∧ ¬ ∃ x r, K x n ∧ X.parse x = some r ∧ r.prog = y.2.1) 0 :=
  Keyed.Proof.asks_reads (fun _ => rfl) fun i p w h => Keyed.Proof.reading_zero fun u _ hu => by
    refine decide_eq_false ?_
    rintro ⟨n, U, rfl, no⟩
    refine no ?_
    have run {k L} (g : Going (s.runs i k) L) (e : n = L.view.rid) : ∃ x r, K x n ∧ X.parse x = some r ∧ r.prog = L.req.prog :=
      let ⟨x, a, b⟩ := hs.1 _ _ _ g; ⟨x, _, e ▸ a, b, rfl⟩
    cases h with
    | start rid hy k => simp at hu
    | join k =>
      rcases hu with hu | ⟨_, hu⟩
      · exact run (.inl k) hu
      · cases hu
    | reply v k e => exact run (.inr k) ((show n = v.rid from hu).trans e)
    | verdict k => exact run (.inr k) hu
    | peek k => obtain ⟨_, hu⟩ := hu; cases hu; exact hs.2 _ _ _ k

/-- The same for steps that take strings. -/
theorem taking_owned (hs : Owned X K s) (c : E.Call) : (taking X I c s).Calls (Sum.elim (fun _ => false) fun y =>
    ∃ n U, y.2.2 = .seed n U ∧ ¬ ∃ x r, K x n ∧ X.parse x = some r ∧ r.prog = y.2.1) 0 :=
  taking_ind X I (J := Owned X K) (M := fun _ p => p.Calls _ 0) owned_aside hs (asks_owned hs c) fun _ _ _ _ _ _ _ h => asks_owned h _

/-- The same for calls for time. -/
theorem Owned.due (hs : Owned X K s) {i k t n U} (e : realStage s i k = some t) (d : t.Due i (.seed n U)) :
    ∃ x r, K x n ∧ X.parse x = some r ∧ r.prog = t.prog := by
  obtain ⟨L, g, rfl⟩ := realStage_some e
  obtain ⟨x, a, b⟩ := hs.1 i k L g
  exact ⟨x, _, d.2 ▸ a, b, rfl⟩

/-- Calls other than starts keep the invariant. -/
theorem owned_code (c : Down S P) (hc : mark (B := B) starts (.inr c) = false) (hs : Owned X K s) :
    Common.Leaves (fun r => Owned X K r.2) (code X I c s) := by
  rcases c with n | ⟨c, r⟩ | ⟨i, z⟩ | ⟨i, m, a, x⟩ | z | ⟨i, k, u, r⟩
  · exact hs
  · by_cases hv : Void c
    · obtain ⟨a, e⟩ := code_void X I (S := S) hv r s
      rw [e]; exact hs
    · rw [code_run X I hv]
      exact Ends.via (taking_ind X I (J := Owned X K) (M := fun _ p => Common.Leaves (fun r => Owned X K r.2) p) owned_aside hs
        (Ends.mono (Keyed.Proof.stepped_asks c s) fun _ => hs.step hc)
        fun i n _ e y s' _ h => Ends.mono (Keyed.Proof.stepped_asks (.reply i n e y) s') fun _ => h.step (c := .reply i n e y) rfl) _
  · simp only [code, salted]
    split_ifs
    · exact Ends.seq _ fun _ => Ends.seq _ fun _ => hs
    · exact hs
  all_goals exact Ends.map _ fun _ => hs

theorem leaves_marked {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {J : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (keep : ∀ x s, o x = false → J s → Common.Leaves (fun r => J r.2) (h x s)) {p : Prog Q R α} (hp : p.Calls o 0) {s} (hs : J s) :
    Common.Leaves (fun r => J r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact Ends.bind (keep x s (by simpa using hp.1) hs) fun r hr => ih r.1 (by simpa using hp.2 r.1) hr

variable (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets)

theorem owned_gate (c) (hc : Top.mark starts c = false) (t) (u : (Z.σ × P.Func) × E.Real) (hs : Owned X K u.2) :
    Common.Leaves (fun r => Owned X K r.2.2) ((gate (RB := RB) T c t).serve (both X I T F opens Z C) u) := by
  refine leaves_marked (o := mark starts) (J := fun u : (Z.σ × P.Func) × E.Real => Owned X K u.2) (fun x v e hv => ?_)
    (by simpa [hc] using gate_mark T starts (fun _ _ _ => rfl) c t) hs
  rcases x with x | x
  · exact Ends.map _ fun _ => hv
  · refine Ends.map' (P := fun r => Owned X K r.2) ?_ fun _ => id
    rw [parties_eq]
    exact Ends.via (owned_code I x e hv) _

/-- With no clash the table gives the program of the one input that has the name. -/
theorem owner_eq {u : Y.Table} (hu : ¬ u.Clash) {x : E.Name} {n : E.Dg} (e : u (.inl x) = some n) (U : E.Sets) :
    u.owner X (S := S) (.inl (.seed n U)) = (X.parse x).map (·.prog) := by
  have h : ∃ x, u (.inl x) = some n := ⟨x, e⟩
  have : h.choose = x := by_contra fun ne => hu ⟨_, _, n, ne, h.choose_spec, e⟩
  simp only [Hashing.Table.owner, dif_pos h, this]

end SeedEngine.Specified.Proof
