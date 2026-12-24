import Sylvanite.Proof.Math.Passwords.ArgonDefs
import Sylvanite.Proof.Math.Passwords.RaidSync
import Sylvanite.Proof.Math.Passwords.HardenStrayLogic
/-! Invariants of the game on cells that speak of the simulator's state and of the calls made. -/
open ENNReal
namespace Sylvanite
namespace Comp.Along
variable {Q σ τ α : Type} {R : Q → Type} {Tr : ∀ q, σ → R q → σ → Prop}

theorem run {Φ : α → σ → Prop} {c : Comp Q R α} (h : ∀ q, τ → PMF (R q × τ)) (π : τ → σ)
    (hh : ∀ q t, ∀ o ∈ (h q t).support, Tr q (π t) o.1 (π o.2)) {t} (hc : Along Tr Φ c (π t)) :
    ∀ o ∈ (c.run h t).support, Φ o.1 (π o.2) := by
  induction c generalizing t with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (hc _ _ (hh q t x hx)) o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (hc x hx) o ho

theorem simI {Q' : Type} {R' : Q' → Type} {h : ∀ q, τ → Comp Q R (R' q × τ)} (I : τ → σ → Prop)
    (hI : ∀ q t s, I t s → Along Tr (fun o s => I o.2 s) (h q t) s) (c : Comp Q' R' α) {t s} (h0 : I t s) :
    Along Tr (fun o s => I o.2 s) (c.sim h t) s := by
  induction c generalizing t s with
  | pure a => exact h0
  | query q k ih => exact (hI q t s h0).bind fun o s e => ih o.1 e
  | sample p k ih => exact fun b _ => ih b h0

theorem of_all {P : α → Prop} {c : Comp Q R α} (h : c.All P) (s) : Along Tr (fun a _ => P a) c s := by
  induction h generalizing s with
  | pure a h => exact h
  | query q k _ ih => exact fun r t _ => ih r t
  | sample p k _ ih => exact fun b e => ih b e s
end Comp.Along

namespace Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp Raid.Sync
open Harden.Sync (settle_fn grant_fn spend_fn)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α σ : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {Tr : ∀ q : MQ ef blank, σ → MR ef blank q → σ → Prop} {I : X.σ → List ℕ → Bool → σ → Prop}

variable (π Tr I) in
/-- An invariant `I` on the simulator's state, the corrupt keys, whether the budget is spent and the state of the calls.
It survives spending the budget, block and environment calls, and steps of the simulator. -/
structure Kept : Prop where
  spent : ∀ t c s, I t c false s → I t c true s
  blk : ∀ b t c p s r s', Tr (.inl (.inr (.inl b))) s r s' → I t c p s → I t c p s'
  env : ∀ q t c p s r s', Tr (.inr q) s r s' → I t c p s → I t c p s'
  sim : ∀ q t c f a s, I t c a.spent s → corAfter q c = f.corrupt →
    Along Tr (fun o s => I o.2.1 f.corrupt o.2.2.2.spent s) (simA ef ob blank X π true q t (f, a)) s

theorem Kept.up (h : Kept π Tr I) {t c s} {p p' : Bool} (e : I t c p s) (k : p → p') : I t c p' s := by
  cases p <;> cases p' <;> first | exact e | exact h.spent _ _ _ e | simp at k

abbrev KT (I : X.σ → List ℕ → Bool → σ → Prop) (s : TS ef ob blank X) (r : σ) : Prop :=
  I s.2.1 s.2.2.1.corrupt s.2.2.2.spent r

theorem Kept.simA (h : Kept π Tr I) (q) {t c} {f : Uc.Fn} {a s} (e : I t c a.spent s) (k : corAfter q c = f.corrupt) :
    Along Tr (fun o s => I o.2.1 o.2.2.1.corrupt o.2.2.2.spent s) (simA ef ob blank X π true q t (f, a)) s :=
  ((h.sim q t c f a s e k).and (.of_all (simA_ext ..) s)).mono fun o _ e => by
    have : o.2.2.1.corrupt = f.corrupt := by rw [e.2.fn]
    exact this ▸ e.1

theorem Kept.tcall (h : Kept π Tr I) (q) (s : TS ef ob blank X) (r) (e : KT I s r) :
    Along Tr (fun o r => KT I o.2 r) (tcall ef ob blank hard S X ver π true q s) r := by
  obtain ⟨l₀, t, f, a⟩ := s
  rcases q with b | n | _ | _ | i | ⟨i, tag, req⟩ | ⟨pk, kref⟩ | ⟨k, tag, x⟩ | ⟨j | ⟨nm, z⟩ | _ | _ | _, resp⟩
  case oprf.finalize.inl =>
    cases e' : f.sessions[j]?.join with
    | none => simp only [Raid.tcall, e']; exact e
    | some s =>
      rw [tcall_fin true e']
      refine (h.simA _ e rfl).bind fun o r e => ?_
      unfold fin2; split
      · exact e
      · rename_i is g k
        have : g.corrupt = o.2.2.1.corrupt := by rw [settle_fn (by split_ifs at k; exact k : _ = some (is, g))]; rfl
        rw [← this] at e; exact e
  · exact fun _ _ k => h.blk _ _ _ _ _ _ _ k e
  · simp only [Raid.tcall]; split_ifs
    exacts [fun _ _ k => h.env _ _ _ _ _ _ _ k e, fun _ _ => e]
  · exact e
  · exact (h.simA _ e rfl).bind fun ⟨_, _, _, _⟩ _ e => e
  · simp only [Raid.tcall]; split_ifs
    · exact e
    · exact (h.simA _ (h.up e fun k => by simp [Aux.recount, show a.spent = true from k]) rfl).map fun _ _ e => e
  · simp only [Raid.tcall]; split_ifs
    · exact e
    · refine (h.simA _ e rfl).bind fun ⟨⟨_, ok⟩, _, g, _⟩ _ e => ?_
      dsimp only; split_ifs
      · exact e
      · exact (h.simA _ e (by rw [grant_fn]; rfl)).bind fun ⟨_, _, _, _⟩ _ e => e
  · exact (h.simA _ e rfl).bind fun ⟨_, _, _, _⟩ _ e => e
  · simp only [Raid.tcall]; split
    · exact e
    · exact (h.simA _ e rfl).bind fun ⟨_, _, _, _⟩ _ e => e
  · simp only [Raid.tcall]; split
    · split_ifs
      · exact e
      · exact fun _ _ k => h.env _ _ _ _ _ _ _ k e
    · exact e
  · exact e
  · exact e
  · simp only [Raid.tcall]; split
    · split_ifs
      · exact fun _ _ k => h.env _ _ _ _ _ _ _ k e
      · exact e
    · exact e

theorem after_sim (sy q old new) (s : TS ef ob blank X) : (after ef ob blank X π sy q old new s).2.1 = s.2.1 ∧
    (after ef ob blank X π sy q old new s).2.2.1 = s.2.2.1 := by
  unfold after
  split
  any_goals split
  any_goals split_ifs
  all_goals exact ⟨rfl, rfl⟩

theorem Kept.top (h : Kept π Tr I) {s} (h0 : I X.init [] false s) (b) (A : Adv M Leak Op Op.Ans α) :
    Along Tr (fun o r => KT I o.2.2 r) (top ef ob blank hard S X ver shape rates π true b A) s := by
  refine Along.simI (fun (g : GS ef ob blank X) r => KT I g.2 r) ?_ A h0
  rintro (q | q | q) ⟨g, l, t, f, a⟩ r e
  · exact (h.simA (.inl q) e rfl).map fun _ _ e => e
  · simp only [tstep]
    obtain ⟨c, a', x, y⟩ := before_ext (π := π) true q g f a
    refine (Along.simI (KT I) h.tcall _ (t := (l, t, f, before shape π true q g f a))
      (h.up e fun k => by rw [y]; exact x.spent k)).bind fun o r e => .map ?_ fun _ _ e => e
    have e : KT I (after ef ob blank X π true q g o.1.2 o.2) r := by
      unfold KT; rw [(after_sim ..).1, (after_sim ..).2]; exact h.up e (after_ext' ..).spent
    generalize after ef ob blank X π true q g o.1.2 o.2 = z at e
    unfold drawn; split
    · exact fun _ _ k => h.up (h.blk _ _ _ _ _ _ _ k e) fun k => by simp [show z.2.2.2.spent = true from k]
    · exact e
  · exact e

end Pw.Raid.Argon
end Sylvanite
