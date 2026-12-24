import MoulinMajority.Witness.Approvals.PassMore
import MoulinMajority.Witness.Bytes.CtlGateFn
import MoulinMajority.Witness.Bytes.RunLayer
import MoulinMajority.Witness.Bytes.Spec
open Moulin.Proof.Box MoulinMajority.Approvals MoulinMajority.Approvals.Wit.Pass
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals

variable {G : Setup} (k : Kit G) (L : ℕ) (g : Gt k L) {α β : Type}

theorem kl_walk_bind {p : Prog (ByteMove G) ByteMove.Reply α} {f : α → Prog (ByteMove G) ByteMove.Reply β} {z : (game k L).σ} {b : β}
    {z' : (game k L).σ} : Walk k L g (p >>= f) z b z' ↔ ∃ a z₁, Walk k L g p z a z₁ ∧ Walk k L g (f a) z₁ b z' := by
  induction p generalizing z with
  | ret a => exact ⟨fun u => ⟨a, z, ⟨rfl, rfl⟩, u⟩, fun ⟨_, _, ⟨e, e'⟩, u⟩ => by subst e e'; exact u⟩
  | draw q f' ih => exact ⟨fun ⟨c, hc, u⟩ => let ⟨a, z₁, v, w⟩ := (ih c).1 u; ⟨a, z₁, ⟨c, hc, v⟩, w⟩,
      fun ⟨a, z₁, ⟨c, hc, v⟩, w⟩ => ⟨c, hc, (ih c).2 ⟨a, z₁, v, w⟩⟩⟩
  | ask x f' ih => exact ⟨fun ⟨y, z₀, t, u⟩ => let ⟨a, z₁, v, w⟩ := (ih y).1 u; ⟨a, z₁, ⟨y, z₀, t, v⟩, w⟩,
      fun ⟨a, z₁, ⟨y, z₀, t, v⟩, w⟩ => ⟨y, z₀, t, (ih y).2 ⟨a, z₁, v, w⟩⟩⟩

def KlEx (p : D G β) (d : Hosts G) (z : (game k L).σ) (P : Option β → Hosts G → (game k L).σ → Prop) : Prop :=
  ∃ r d' z', Walk k L g (p d) z (r, d') z' ∧ P r d' z'
variable {k L g} {d : Hosts G} {z : (game k L).σ} {P : Option β → Hosts G → (game k L).σ → Prop}

theorem kl_ex_ret {r : Option β} {d' : Hosts G} {p : D G β} (e : p d = .ret (r, d')) (u : P r d' z) : KlEx k L g p d z P :=
  ⟨r, d', z, e ▸ ⟨rfl, rfl⟩, u⟩
theorem kl_ex_pure (a : β) (u : P (some a) d z) : KlEx k L g (pure a) d z P := kl_ex_ret rfl u
theorem kl_ex_get {P : Option (Hosts G) → Hosts G → (game k L).σ → Prop} (u : P (some d) d z) :
    KlEx k L g get d z P := kl_ex_ret rfl u
theorem kl_ex_modify {P : Option Unit → Hosts G → (game k L).σ → Prop} (f : Hosts G → Hosts G)
    (u : P (some ⟨⟩) (f d) z) : KlEx k L g (modify f) d z P := kl_ex_ret rfl u
theorem kl_ex_need {P : Option Unit → Hosts G → (game k L).σ → Prop} {c : Prop} (hc : c) (u : P (some ()) d z) :
    KlEx k L g (Approvals.need c) d z P := by
  unfold Approvals.need; rw [if_pos hc]; exact kl_ex_pure () u
theorem kl_ex_bind {p : D G α} {f : α → D G β}
    (u : KlEx k L g p d z fun r d₁ z₁ => match r with | some a => KlEx k L g (f a) d₁ z₁ P | none => P none d₁ z₁) :
    KlEx k L g (p >>= f) d z P := by
  have e : (p >>= f) d = p d >>= fun r => match r.1 with | some a => f a r.2 | none => .ret (none, r.2) := by
    show (p d >>= fun r => _) = _
    congr 1; funext ⟨r, s⟩; cases r <;> rfl
  obtain ⟨r, d₁, z₁, w, v⟩ := u
  cases r with
  | none => exact ⟨none, d₁, z₁, by rw [e]; exact (kl_walk_bind k L g).2 ⟨_, _, w, rfl, rfl⟩, v⟩
  | some a =>
    obtain ⟨r', d', z', w', v'⟩ := v
    exact ⟨r', d', z', by rw [e]; exact (kl_walk_bind k L g).2 ⟨_, _, w, w'⟩, v'⟩
theorem kl_ex_pass (x : ByteMove G) (f : x.Reply → Option β) {y : x.Reply} {z' : (game k L).σ} (s : BStep k L g x z y z')
    (u : P (f y) d z') : KlEx k L g (Approvals.pass x f) d z P :=
  ⟨f y, d, z', ⟨y, z', s, rfl, rfl⟩, u⟩

theorem kl_bstep_hash (x : Bytes) : BStep k L g (.fn (.hash x)) z (g (.inr (.inr (.inl (.hash x))))) z :=
  (gf_hash k (lost L) (fun w => g (.inr w)) x z z _).2 ⟨rfl, rfl⟩
theorem kl_bstep_ora (q : Ora) : BStep k L g (.ora q) z (g (.inr (.inl (.inr (.inr q))))) z :=
  (gf_ora k (lost L) (fun w => g (.inr w)) q z z _).2 ⟨rfl, rfl⟩
variable {h : Bytes → Dig} {o : Oracles}
theorem kl_ex_hashed (hh : ∀ x, (g (.inr (.inr (.inl (.hash x)))) : Dig) = h x) (w : String) (parts : List Bytes)
    {P : Option Bytes → Hosts G → (game k L).σ → Prop} (u : P (some (hashOf h w parts)) (d.saw [encode (label w :: parts)]) z) :
    KlEx k L g (hashed w parts) d z P :=
  ⟨_, _, z, ⟨_, z, kl_bstep_hash (encode (label w :: parts)), rfl, rfl⟩,
    (congrArg (fun v : Dig => P (some (List.ofFn v)) (d.saw [encode (label w :: parts)]) z) (hh _)).mpr u⟩
theorem kl_ex_ora (ho : ∀ q : Ora, (g (.inr (.inl (.inr (.inr q)))) : q.Ans) = o q) (q : Ora)
    {P : Option q.Ans → Hosts G → (game k L).σ → Prop} (u : P (some (o q)) d z) : KlEx k L g (ora q) d z P :=
  kl_ex_pass (.ora q) some (kl_bstep_ora q) ((congrArg (fun v => P (some v) d z) (ho q)).mpr u)
theorem kl_ex_keyHash (hh : ∀ x, (g (.inr (.inr (.inl (.hash x)))) : Dig) = h x)
    (ho : ∀ q : Ora, (g (.inr (.inl (.inr (.inr q)))) : q.Ans) = o q) (r : Report)
    {P : Option Bytes → Hosts G → (game k L).σ → Prop}
    (u : P (some (Approvals.keyOf o h r.rho r.t)) (d.saw [keyIn o h r, imageIn o r]) z) : KlEx k L g r.keyHash d z P := by
  unfold Report.keyHash
  refine kl_ex_bind (kl_ex_ora ho _ ?_)
  refine kl_ex_bind (kl_ex_hashed hh _ _ ?_)
  exact kl_ex_hashed hh _ _ u

theorem kl_ex_respond (hh : ∀ x, (g (.inr (.inr (.inl (.hash x)))) : Dig) = h x)
    (ho : ∀ q : Ora, (g (.inr (.inl (.inr (.inr q)))) : q.Ans) = o q) {c : ℕ} {τ : Trace G} {common private' : Bytes}
    (e : d.traces[c]? = some τ) (lv : τ.live) (free : τ.stores → d.read k (k.host τ.party) τ.new = none)
    {y : Option Bytes} {z' : (game k L).σ} (s : BStep k L g (.reply c common private') z y z') :
    KlEx k L g (Approvals.act k (.reply c common private')) d z fun r d' z'' =>
      r = y ∧ d' = Held.replied o h d c τ common private' (τ.stores ∧ ∃ b ∈ y, 1 < b.length) ∧ z'' = z' := by
  unfold Approvals.act respond
  refine kl_ex_bind (kl_ex_get ?_)
  dsimp only
  rw [e]
  refine kl_ex_bind (kl_ex_need lv ?_)
  dsimp only
  rw [if_neg fun u => u.2 (free u.1)]
  by_cases n0 : τ.n = 0
  · rw [if_pos n0]
    refine kl_ex_bind (kl_ex_hashed hh _ _ ?_)
    dsimp only
    refine kl_ex_bind (kl_ex_hashed hh _ _ ?_)
    dsimp only
    refine kl_ex_bind (kl_ex_modify _ ?_)
    dsimp only
    refine kl_ex_bind (kl_ex_pass _ id s ?_)
    cases y with
    | none => exact ⟨rfl, by simp [Held.replied, Hosts.saw, Trace.inputs, Trace.next, if_pos n0], rfl⟩
    | some b =>
      dsimp only [id]
      by_cases a : (τ.joins = true ∧ τ.n = if τ.makes = true then 26 else 5) ∧ 1 < b.length
      · rw [if_pos a]
        refine kl_ex_bind (kl_ex_keyHash hh ho _ ?_)
        dsimp only
        refine kl_ex_bind (kl_ex_modify _ ?_)
        dsimp only
        refine kl_ex_pure b ⟨rfl, ?_, rfl⟩
        have hs : decide (τ.stores ∧ ∃ b' ∈ some b, 1 < b'.length) = true :=
          decide_eq_true ⟨by simpa [Trace.stores] using a.1, b, rfl, a.2⟩
        rw [hs]
        simp only [Held.replied, Hosts.saw, Trace.inputs, Trace.next, if_pos n0, if_true, List.cons_append, List.nil_append]
      · rw [if_neg a]
        refine kl_ex_pure b ⟨rfl, ?_, rfl⟩
        have hs : decide (τ.stores ∧ ∃ b' ∈ some b, 1 < b'.length) = false :=
          decide_eq_false fun ⟨u, b', hb, l⟩ => a ⟨by simpa [Trace.stores] using u, by cases hb; exact l⟩
        rw [hs]
        simp only [Held.replied, Hosts.saw, Trace.inputs, Trace.next, if_pos n0, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
  · rw [if_neg n0]
    refine kl_ex_bind (kl_ex_pure _ ?_)
    dsimp only
    refine kl_ex_bind (kl_ex_hashed hh _ _ ?_)
    dsimp only
    refine kl_ex_bind (kl_ex_modify _ ?_)
    dsimp only
    refine kl_ex_bind (kl_ex_pass _ id s ?_)
    cases y with
    | none => exact ⟨rfl, by simp [Held.replied, Hosts.saw, Trace.inputs, Trace.next, if_neg n0], rfl⟩
    | some b =>
      dsimp only [id]
      by_cases a : (τ.joins = true ∧ τ.n = if τ.makes = true then 26 else 5) ∧ 1 < b.length
      · rw [if_pos a]
        refine kl_ex_bind (kl_ex_keyHash hh ho _ ?_)
        dsimp only
        refine kl_ex_bind (kl_ex_modify _ ?_)
        dsimp only
        refine kl_ex_pure b ⟨rfl, ?_, rfl⟩
        have hs : decide (τ.stores ∧ ∃ b' ∈ some b, 1 < b'.length) = true :=
          decide_eq_true ⟨by simpa [Trace.stores] using a.1, b, rfl, a.2⟩
        rw [hs]
        simp only [Held.replied, Hosts.saw, Trace.inputs, Trace.next, if_neg n0, if_true, List.cons_append, List.nil_append]
      · rw [if_neg a]
        refine kl_ex_pure b ⟨rfl, ?_, rfl⟩
        have hs : decide (τ.stores ∧ ∃ b' ∈ some b, 1 < b'.length) = false :=
          decide_eq_false fun ⟨u, b', hb, l⟩ => a ⟨by simpa [Trace.stores] using u, by cases hb; exact l⟩
        rw [hs]
        simp only [Held.replied, Hosts.saw, Trace.inputs, Trace.next, if_neg n0, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
end MoulinMajority.OnBytes.Witness
