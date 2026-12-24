import ExactSeeds.Robust.Proof.RunsFirst
import ExactSeeds.Robust.Proof.RulesCore
/-! # What one ask does to the true values and to the values shown -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Sound
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)
open Runs (Scene laid go_eq reply_eq challenges_host step_before settle_eq)
open ExactSeeds.Proof.Loop (law_pure law_bind law_sample_seq law_map many many_zero many_succ zero_mem_nonce)

/-! ## Facts on all results of positive chance -/

section Sure
variable {α β : Type}
/-- Programs that draw and call nothing. -/
abbrev Coins := Prog Empty fun _ => Unit
/-- Each result of positive chance meets `P`. -/
def Sure (P : α → Prop) (p : Coins α) : Prop := ∀ a ∈ (law p).support, P a
theorem sure_pure {P : α → Prop} {a : α} (h : P a) : Sure P (pure a) := fun b hb => by
  rw [law_pure, PMF.mem_support_pure_iff] at hb
  exact hb ▸ h
theorem sure_bind {P : β → Prop} {p : Coins α} {k : α → Coins β} (h : ∀ a ∈ (law p).support, Sure P (k a)) : Sure P (p >>= k) :=
  fun b hb => by
    rw [law_bind, PMF.mem_support_bind_iff] at hb
    exact let ⟨a, ha, hb⟩ := hb; h a ha b hb
theorem sure_of_leaves {P : α → Prop} {p : Coins α} (h : Leaves P p) : Sure P p := by
  induction p with
  | ret a => exact sure_pure h
  | draw l k ih => exact sure_bind (p := sample l) fun a _ => ih a (h a)
  | ask x => exact x.elim
theorem sure_serve {Q σ : Type} {R : Q → Type} {I : σ → Prop} {h : (x : Q) → σ → Coins (R x × σ)}
    (hI : ∀ x s, I s → Sure (fun y => I y.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : I s) : Sure (fun y => I y.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact sure_pure hs
  | draw l k ih => exact sure_bind (p := sample l) fun a _ => ih a hs
  | ask x k ih => exact sure_bind fun r hr => ih _ (hI x s hs r hr)
theorem mem_many_all {p : PMF α} {d : α} (hd : d ∈ p.support) :
    ∀ {n : ℕ} {v : ℕ → α}, v ∈ (many n p d).support → ∀ i, v i ∈ p.support
  | 0, v, hv, i => by
    rw [many_zero, PMF.mem_support_pure_iff] at hv
    exact hv ▸ hd
  | n + 1, v, hv, i => by
    rw [many_succ, PMF.mem_support_bind_iff] at hv
    obtain ⟨a, ha, hv⟩ := hv
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    cases i with
    | zero => exact ha
    | succ i => exact mem_many_all hd hu i
end Sure

/-! ## The two kinds of step -/

variable {E : Scene} {st : E.St}
/-- `c t₀` from a request and its first reply. -/
abbrev hints (E : Scene) := hintOf (Γ := E.Γ) E.H E.pk
theorem chal_eq (r : Request E.Γ) (v : List Reply) : E.chal r v = chalOf E.H E.pk r v.head? := by
  rcases v with _ | ⟨x, v⟩
  · rfl
  · cases x <;> rfl
theorem eps_eq (r : Request E.Γ) (v : List Reply) : E.eps r v = hints E r v.head? := funext fun a => by
  rw [Scene.eps, chal_eq]; rfl
theorem stepAt_hints (r : Request E.Γ) (v : List Reply) : E.stepAt r v = stepAt (hints E) r v := by
  rw [Scene.stepAt, eps_eq]; rfl
/-- A value shown is the value of its place on the wires `h`, under the errors `err`. -/
def Shown (h : Held E.ρ) (err : Name → Bool → Option (PerSlot (ℕ → Fp))) : Request E.Γ × List Reply × ℕ × Val → Prop
  | (r, v, a, .shifts y) => ∃ δ, err (r.name a) (v.length == 3) = some δ ∧ y = onSlots E.Γ.σ (v.length == 3) fun P j =>
      (h.slots (r.name a) P j).shift P (shiftsOf E.s (E.chal r v a).2 P) (δ P j)
  | (r, v, a, .marks y) => ∀ u s, v = u ++ [.shifts s] → y = E.markV r h (v.length == 4) a (s a)
  | (r, v, a, .residues y) => ∃ g, E.stepAt r v = .low a g ∧ y = E.lowAt r h v a g ∨
      ∃ D, E.stepAt r v = .band a g D ∧ y = E.bandAt r h g D
/-- The step keeps the wires, lets no batch go on, and shows values of places of runs. -/
def Quiet (st st' : E.St) : Prop := st'.values = st.values ∧ (∀ b, Going st' b → Going st b) ∧
  ∀ e ∈ st'.seen, e ∈ st.seen ∨ (∃ j, Has st j e.1) ∧ e.2.2.1 < e.1.attempts.length ∧ Shown st.values st'.errors e
/-- The step lets a batch go on, which lays its wires. -/
def Went (st st' : E.St) : Prop := ∃ (b : ℕ) (B : Batch E.Γ.N) (named : ℕ → Vec 6 ℤ) (k f g ω ζ : _), MayGo E.C E.cap st b B ∧
  (∀ g p, 0 ≤ named g p ∧ named g p ≤ E.Γ.f * 1023) ∧
  (∀ i, k i ∈ (nonce 3).support) ∧ (∀ i, f i ∈ (nonce 2).support) ∧ st'.values = laid E B.req b named st.values k f g ω ζ ∧
  st'.batches = st.batches.set b { B with going := true } ∧ st'.seen = st.seen ∧ st'.errors = st.errors
theorem quiet_same {st' : E.St} (e : st'.values = st.values) (e' : st'.batches = st.batches) (e'' : st'.seen = st.seen) : Quiet st st' :=
  ⟨e, fun _ ⟨B, h, k⟩ => ⟨B, e' ▸ h, k⟩, fun _ h => .inl (e'' ▸ h)⟩
theorem quiet_refl : Quiet st st := quiet_same rfl rfl rfl
theorem quiet_set {st' : E.St} {b B B'} (h : st.batches[b]? = some B) (k : B'.going = true → B.going = true)
    (e : st'.values = st.values) (e' : st'.batches = st.batches.set b B') (e'' : st'.seen = st.seen) : Quiet st st' := by
  refine ⟨e, fun c ⟨D, hD, g⟩ => ?_, fun _ h => .inl (e'' ▸ h)⟩
  rcases going_set h (e' ▸ hD) with q | ⟨rfl, rfl⟩
  exacts [⟨D, q, g⟩, ⟨B, h, k g⟩]
theorem quiet_seen {r v a y err} (hC : #E.C ≤ E.Γ.f) (m : MayLook E.C st r v a) (s : Shown st.values err (r, v, a, y)) :
    Quiet st { st with seen := (r, v, a, y) :: st.seen, errors := err } := by
  obtain ⟨j, hj, hc⟩ := exists_honest hC (P := r.O) (by have := m.1; omega)
  obtain ⟨x, hx, e, -⟩ := m.2.1 j hj hc
  exact ⟨rfl, fun _ => id, fun e' he => (List.mem_cons.1 he).elim 
    (fun k => .inr (by subst k; exact ⟨⟨j, x, hx, e⟩, m.2.2.1, s⟩)) .inl⟩
theorem quiet_look (hC : #E.C ≤ E.Γ.f) (r v a named) : Leaves (fun y => Quiet st y.2) (E.host (.inr (.look r v a named)) st) := by
  simp only [Scene.host, host, challenges_host, pure_bind]
  by_cases h : MayLook E.C st r v a
  · refine (congrArg _ (if_pos h)).mpr ?_
    split
    · exact quiet_seen hC h ⟨_, by simp, rfl⟩
    · split_ifs
      · exact quiet_seen hC h fun u s e => by cases (List.append_singleton_inj.1 (show [_] ++ [_] = _ from e)).2; rfl
      · exact quiet_refl
    · split_ifs
      · exact quiet_seen hC h ⟨_, by simp, rfl⟩
      · exact quiet_refl
    · split_ifs
      · exact quiet_seen hC h fun u s e => by cases (List.append_singleton_inj.1 (show [_, _, _] ++ [_] = _ from e)).2; rfl
      · exact quiet_refl
      · exact quiet_refl
    · exact quiet_refl
  · exact (congrArg _ (if_neg h)).mpr quiet_refl
theorem quiet_reply (i n x) : Leaves (fun y => Quiet st y.2) (E.host (.inr (.reply i n x)) st) := by
  rcases hr : (st.party i).runs[n]? with _ | ⟨r, v, _ | _⟩
  · simp only [Scene.host, host, hr]; exact quiet_refl
  · simp only [Scene.host, host, hr]; exact quiet_refl
  by_cases hi : i ∈ E.C
  · simp only [Scene.host, host, hr, if_pos hi]; exact quiet_refl
  by_cases ok : Runs.Allowed r v x st
  · rw [reply_eq hr hi ok]
    refine ⟨rfl, fun _ => id, fun e he => (List.mem_append.1 he).symm.imp_right fun he => ?_⟩
    have has : ∃ j, Has st j r := ⟨i, _, List.mem_of_getElem? hr, rfl⟩
    rcases q : E.stepAt r (v ++ [x]) with _ | _ | _ | _ | _ | _ | ⟨a, g⟩ | ⟨a, g, D⟩ | _ | _ <;> rw [q] at he <;> cases he
    · obtain ⟨_, _, _, _, _, _, -, -, l, -⟩ := shape_of (stepAt_hints r _ ▸ q) rfl
      exact ⟨has, l, g, .inl ⟨q, rfl⟩⟩
    · contradiction
    · obtain ⟨_, _, _, _, _, _, -, -, l, -⟩ := shape_of (stepAt_hints r _ ▸ q) rfl
      exact ⟨has, l, g, .inr ⟨D, q, rfl⟩⟩
    · contradiction
  · simp only [Scene.host, host, hr, if_neg hi, challenges_host, pure_bind]
    refine (congrArg _ (if_neg fun m => ok fun k a g e => ?_)).mpr quiet_refl
    rw [← step_before x] at e
    have e' : r.step (fun a => scale (E.chal r (v ++ [x]) a).2 (low (image E.a.2 E.s))) v = _ := e
    rwa [e'] at m
/-- Each answer of the host on the true values takes a step of one of the two kinds. -/
theorem host_kinds (hC : #E.C ≤ E.Γ.f) (x) (st : E.St) : Sure (fun y => Quiet st y.2 ∨ Went st y.2) (E.host x st) := by
  rcases x with y | ask
  · exact y.elim
  have quiet {p : Coins (Answer E.ρ × E.St)} (h : Leaves (fun y => Quiet st y.2) p) : Sure (fun y => Quiet st y.2 ∨ Went st y.2) p :=
    fun y hy => .inl (sure_of_leaves h y hy)
  cases ask with
  | go b z named =>
    simp only [Scene.host, host]; split
    · split_ifs with h
      · erw [go_eq]
        simp only [bind_assoc, pure_bind]
        exact sure_bind fun k hk => sure_bind fun f hf => sure_bind fun g _ => sure_bind fun ω _ => sure_bind fun ζ _ =>
          sure_pure (.inr ⟨b, _, named, k, f, g, ω, ζ, ⟨‹_›, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2,
            mem_many_all (zero_mem_nonce 3) hk, mem_many_all (zero_mem_nonce 2) hf, rfl, rfl, rfl, rfl⟩)
      · exact quiet quiet_refl
    · exact quiet quiet_refl
  | look r v a named => exact quiet (quiet_look hC r v a named)
  | reply i n x => exact quiet (quiet_reply i n x)
  | name r =>
    refine quiet ⟨rfl, fun b ⟨B, h, e⟩ => ⟨B, ?_, e⟩, fun _ => .inl⟩
    rw [List.getElem?_append] at h
    split_ifs at h
    · exact h
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h); cases e
  | spoil b =>
    refine quiet ?_
    simp only [Scene.host, host]; split
    · exact quiet_set ‹st.batches[b]? = _› (by exact id) rfl rfl rfl
    · exact quiet_refl
  | verdict i b pass =>
    refine quiet ?_
    simp only [Scene.host, host]; split
    · split_ifs
      · exact quiet_set ‹st.batches[b]? = _› (by exact id) rfl rfl rfl
      · exact quiet_refl
    · exact quiet_refl
  | start i r =>
    refine quiet ?_
    simp only [Scene.host, host]
    split_ifs
    · obtain ⟨s', e, e', -⟩ := settle_eq r { st with party := update st.party i (Runs.started r (st.party i)) }
      erw [e]
      exact quiet_same (by rw [e']) (by rw [e']) (by rw [e'])
    · exact quiet_same rfl rfl rfl
    · exact quiet_refl
  | approve | restart => exact quiet (quiet_same rfl rfl rfl)
  | join | closeRun =>
    refine quiet ?_
    simp only [Scene.host, host]; split
    · split_ifs <;> exact quiet_same rfl rfl rfl
    · exact quiet_refl
  | _ =>
    refine quiet ?_
    simp only [Scene.host, host]
    split_ifs <;> exact quiet_same rfl rfl rfl
end ExactSeeds.Robust.Proof.Sound
