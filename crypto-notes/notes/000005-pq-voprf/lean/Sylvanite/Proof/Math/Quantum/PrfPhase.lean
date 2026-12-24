import Sylvanite.Proof.Math.Quantum.PrfTrans
import Sylvanite.Proof.Math.Quantum.OmuExtIdeal
import Sylvanite.Proof.Math.Final.Early
/-! What the keys phase asks and what it leaves. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

/-- A program sees a function only where it asks. -/
theorem Comp.Cost.eval_congr {Q α : Type} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R α}
    (h : c.Cost w 0) {H H' : ∀ q, R q} (e : ∀ q, w q = 0 → H q = H' q) : c.eval H = c.eval H' := by
  generalize hn : 0 = n at h
  induction h with
  | pure a n => rfl
  | sample p k n _ ih => simp only [eval_sample, ih _ hn]
  | query q k n _ ih => simp only [eval_query, e q (by omega), ih _ (by omega)]

theorem Comp.Cost.log_zero {Q α : Type} {R : Q → Type} [DecidableEq Q] {D} {w : Q → ℕ}
    {c : Comp Q R α} (h : c.Cost w 0) : ∀ o ∈ (c.run (ro D) []).support, ∀ e ∈ o.2, w e.1 = 0 := by
  intro o ho e he
  have := h.run_measure (h := ro D) (fun L : Log Q R => (L.map fun e => w e.1).sum)
    (fun q L o ho => by rcases mem_support_ro D ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, add_comm])
    [] o ho
  have h2 := List.single_le_sum (l := o.2.map fun e => w e.1) (by simp) _ (List.mem_map_of_mem he)
  simp at this; omega

namespace Final.QPrf
open Quantum Suite Suite.QPrf Function Bridge Seeding
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}

/-- Zero on the queries that KeyGen may ask. -/
def wKey : TQ C N → ℕ
  | .inr (.inl (.inl (.expA _))) | .inr (.inl (.inr (.inr _))) | .inr (.inr _) => 0
  | _ => 1

theorem cost_keyGenZ (seed) : ((C.seeding N).keyGen seed).Cost (fun q => wKey (.inr q)) 0 := by
  let v : (C.suite N).Q → ℕ := fun | .inl (.kid ..) => 0 | q => wKey (C := C) (.inr (.inl q))
  have one : ∀ t, ((C.seeding N).keyAttempt t).Cost v 0 := fun t => by
    refine .bind (m := 0) (Cost.ask _) fun r => ?_
    dsimp only
    split
    · split_ifs
      · split
        · refine .bind (m := 0) (Cost.subst (fun q => Cost.ask (w := v) (.inr (.inr q)))
            (Cost.zero _)) fun π => ?_
          split
          exacts [.bind (m := 0) (Cost.ask _) fun _ => .pure _ _, .pure _ _]
        · exact .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  refine .bind (m := 0) (.bind (m := 0) (n := 0) (cost_forFin (m := 0) fun _ => Cost.ask _) fun _ =>
    cost_forFin (m := 0) fun _ => Cost.ask _) fun ts => Cost.subst (w := v) (fun q => ?_) ?_
  · rcases q with (_ | _ | _ | _ | _ | _) | q
    case inl.kid =>
      exact .bind (m := 0) (Cost.ask _) fun _ => .bind (m := 0) (Cost.ask _) fun _ => Cost.ask _
    all_goals exact Cost.ask _
  · induction List.finRange (C.suite N).P.keyTries with
    | nil => exact .pure _ _
    | cons t l ih =>
      exact .bind (m := 0) ((one _).map _) fun o => by cases o; exacts [ih, .pure _ _]

theorem cost_keyGenT (s) : ((typed T.W (attempts T.W) T.Good).keyGen s).Cost wKey 0 := by
  simp only [typed]
  split
  · exact .pure _ _
  refine Cost.liftR (.bind (m := 0) ((cost_keyGenZ _).map _) fun o => ?_)
  obtain ⟨l, _ | ⟨a, k⟩⟩ := o
  · exact .pure _ _
  · exact .bind (m := 0) (Cost.ask _) fun _ => .pure _ _

theorem cost_keys (u) : ((typed T.W (attempts T.W) T.Good).keys u).Cost wKey 0 := by
  induction u with
  | zero => exact .pure _ _
  | succ n ih =>
    exact .bind (m := 0) ih fun _ => .bind (m := 0) (.sample _ _ _ fun s => cost_keyGenT T s)
      fun _ => .pure _ _

/-- The hashes that depend on a key id. -/
def wId : Q₂ C N → ℕ
  | .inl (.h1 ..) | .inl (.ht ..) | .inl (.h2 ..) | .inl (.hc ..) => 1
  | _ => 0

/-- The table of the keys phase holds no hash that depends on a key id. -/
theorem phase_table {o} (ho : o ∈ (phase T u).support) : ∀ e ∈ o.2, wId e.1 = 0 := by
  refine Cost.log_zero (Cost.subst (fun q => ?_) (cost_keys T u)) o ho
  rcases q with q | ((_ | _ | _ | _ | _ | _) | q | q) | q <;>
    first | exact .pure _ _ | exact Cost.ask _ | exact (Cost.ask _).mono (Nat.zero_le _)

theorem ends_subst {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {p : α → Prop} {c : Comp Q R α}
    (h : c.Ends p) (g : ∀ q, Comp Q' R' (R q)) : (c.subst g).Ends p := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact Ends.bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

include T in
theorem ends_keyGenZ (seed) : ((C.seeding N).keyGen seed).Ends
    fun o => ∀ k, o = some k → Decrypts k.2 := by
  have one : ∀ t, ((C.seeding N).keyAttempt t).Ends fun o => ∀ k, o = some k → Decrypts k := by
    intro t
    refine Ends.bind' _ fun r => ?_
    dsimp only
    split
    · split_ifs with h
      · split
        · refine Ends.bind' _ fun π => ?_
          split
          · exact Ends.bind' _ fun _ => .pure _ fun k e => by
              cases e; exact keysDecrypt T.noWrap _ rfl h.2
          · exact .pure _ (by simp)
        · exact .pure _ (by simp)
      · exact .pure _ (by simp)
    · exact .pure _ (by simp)
  refine Ends.bind' _ fun ts => ends_subst ?_ _
  induction List.finRange (C.suite N).P.keyTries with
  | nil => exact .pure _ (by simp)
  | cons t l ih =>
    refine Ends.bind (P := fun o => ∀ k, o = some k → Decrypts k.2)
      ((one _).bind fun o ho => .pure _ ?_) fun o ho => ?_
    · cases o <;> simp_all
    · cases o; exacts [ih, .pure _ ho]

/-- The keys that were made decrypt. -/
theorem phase_keys {o} (ho : o ∈ (phase T u).support) :
    o.1.length = u ∧ ∀ k ∈ o.1, ∀ a, k.2 = some a → Decrypts a.1.1 := by
  refine Ends.support (P := fun ks : List (Made C N) => ks.length = u ∧
    ∀ k ∈ ks, ∀ a, k.2 = some a → Decrypts a.1.1) (ends_subst ?_ _) _ _ o ho
  clear ho
  have one : ∀ s, ((typed T.W (attempts T.W) T.Good).keyGen s).Ends
      fun k => ∀ a, k.2 = some a → Decrypts a.1.1 := fun s => by
    simp only [typed]
    split
    · exact .pure _ (by simp)
    rename_i seed _
    have h0 : ((attempts T.W).keyGen seed).Ends fun o => ∀ k, o.2 = some k → Decrypts k.2 :=
      (ends_keyGenZ T seed).bind (f := fun o => Comp.pure (0, o)) fun o ho => .pure _ ho
    refine ends_subst (h0.bind fun o ho => ?_) _
    obtain ⟨l, _ | ⟨a, k⟩⟩ := o
    · exact .pure _ (by simp)
    · exact Ends.bind' _ fun _ => .pure _ fun b e => by
        have : k = b.1.1 := congrArg (·.1.1) (Option.some.inj e)
        exact this ▸ ho (a, k) rfl
  induction u with
  | zero => exact .pure _ ⟨rfl, fun _ h => by cases h⟩
  | succ n ih =>
    refine ih.bind fun ks h => Ends.bind (c := (typed T.W (attempts T.W) T.Good).make)
      (.sample _ _ one) fun k hk => .pure _ ⟨List.length_append.trans (congrArg (· + 1) h.1), fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [h.2 x hx, List.mem_singleton.1 hx ▸ hk]

theorem sks_decrypts {o} (ho : o ∈ (phase T u).support) {d} (hd : Decrypts d) (j) :
    Decrypts (sks u d o.1 j) := by
  unfold sks
  cases e : key? o.1 j with
  | none => exact hd
  | some k =>
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    exact (phase_keys T ho).2 x (List.mem_of_getElem? hx) k e

omit T in
theorem sks_inj {ks : List (Made C N)} (h : Distinct u ks) (d) :
    Injective fun j => (sks u d ks j).kid := by
  have : (fun j => (sks u d ks j).kid) = h.choose := funext fun j => by
    unfold sks
    cases e : key? ks j with
    | none => simp [h]
    | some k => exact (h.choose_spec.2 j k e).symm
  exact this ▸ h.choose_spec.1

end Final.QPrf
end Sylvanite
