import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordBridge
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordCert
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPoints
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open MoulinMajority.ByteBlame.Road.Gate (Only Inner)
variable {G : Setup} {α β γ δ : Type}

def SeenIn (d : Hosts G) (l : List Point) (d' : Hosts G) (l' : List Point) : Prop :=
  (∀ z ∈ l, z ∈ l') ∧ ∃ s, d'.seen = s ++ d.seen ∧ ∀ y ∈ s, (Sum.inr (Fun.hash y) : Point) ∈ l'
theorem SeenIn.same {d d' : Hosts G} {l l' : List Point} (e : d'.seen = d.seen) (h : ∀ z ∈ l, z ∈ l') : SeenIn d l d' l' :=
  ⟨h, [], e, fun _ h => nomatch h⟩
theorem SeenIn.trans {d d₁ d₂ : Hosts G} {l l₁ l₂ : List Point} (a : SeenIn d l d₁ l₁) (b : SeenIn d₁ l₁ d₂ l₂) :
    SeenIn d l d₂ l₂ := by
  obtain ⟨a1, s, a2, a3⟩ := a
  obtain ⟨b1, s', b2, b3⟩ := b
  refine ⟨fun z hz => b1 z (a1 z hz), s' ++ s, by rw [b2, a2, List.append_assoc], fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact b3 y hy
  · exact b1 _ (a3 y hy)
theorem SeenIn.mem {d d' : Hosts G} {l l' : List Point} (a : SeenIn d l d' l') {s : List Bytes} (e : d'.seen = s ++ d.seen) :
    ∀ y ∈ s, (Sum.inr (Fun.hash y) : Point) ∈ l' := by
  obtain ⟨-, s', a2, a3⟩ := a
  rw [List.append_cancel_right (e.symm.trans a2)]; exact a3

section
variable (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables)
def Logs (p : D G γ) : Prop := ∀ d (b : Lower k last × List Point) r d' b',
  Approvals.Path (LowerAct k last X) (p d) b (r, d') b' → SeenIn d b.2 d' b'.2
variable {k last X}
theorem logs_ret {p : D G γ} (h : ∀ d, ∃ r d', p d = .ret (r, d') ∧ d'.seen = d.seen) : Logs k last X p := by
  intro d b r d' b' u
  obtain ⟨r₀, d₀, e, es⟩ := h d
  rw [e] at u
  obtain ⟨e1, rfl⟩ := u
  cases e1
  exact SeenIn.same es fun _ h => h
theorem logs_pure (a : γ) : Logs k last X (pure a) := logs_ret fun d => ⟨some a, d, rfl, rfl⟩
theorem logs_fail : Logs k last X (failure : D G γ) := logs_ret fun d => ⟨none, d, rfl, rfl⟩
theorem logs_get : Logs k last X (get : D G _) := logs_ret fun d => ⟨some d, d, rfl, rfl⟩
theorem logs_modify {u : Hosts G → Hosts G} (h : ∀ s, (u s).seen = s.seen) : Logs k last X (modify u : D G PUnit) :=
  logs_ret fun d => ⟨some ⟨⟩, u d, rfl, h d⟩
theorem logs_need (c : Prop) : Logs k last X (Approvals.need c) := by
  unfold Approvals.need; split_ifs; exacts [logs_pure _, logs_fail]
theorem logs_bind {p : D G δ} {f : δ → D G γ} (hp : Logs k last X p) (hf : ∀ a, Logs k last X (f a)) :
    Logs k last X (p >>= f) := by
  intro d b r d' b' u
  rw [ByteBlame.Road.Gate.d_bind] at u
  obtain ⟨⟨r₁, d₁⟩, b₁, v, w⟩ := path_bind.1 u
  have h1 := hp d b r₁ d₁ b₁ v
  cases r₁ with
  | none => obtain ⟨e, rfl⟩ := w; cases e; exact h1
  | some a => exact h1.trans (hf a d₁ b₁ r d' b' w)
theorem logs_map {p : D G δ} (f : δ → γ) (h : Logs k last X p) : Logs k last X (f <$> p) :=
  logs_bind (f := fun a => pure (f a)) h fun _ => logs_pure _
theorem logs_ora (z : Ora) : Logs k last X (ora z) := by
  rintro d b r d' b' ⟨y, b₁, ⟨pts, -, e⟩, e1, rfl⟩
  cases e1
  exact SeenIn.same rfl fun z hz => by rw [e]; exact List.mem_append_left _ hz
theorem logs_hashed (w : String) (parts : List Bytes) : Logs k last X (hashed w parts) := by
  rintro d ⟨b0, l0⟩ r d' b' ⟨y, ⟨b1, l1⟩, m, e1, rfl⟩
  cases e1
  obtain ⟨-, -, e⟩ := lowerAct_hash m
  subst e
  exact ⟨fun z hz => List.mem_append_left _ hz, [encode (label w :: parts)], rfl,
    fun y hy => by rw [List.mem_singleton.1 hy]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
theorem logs_key (r : Report) : Logs k last X r.keyHash :=
  logs_bind (logs_ora _) fun _ => logs_bind (logs_hashed _ _) fun _ => logs_hashed _ _
theorem logs_holding (r : Report) : Logs k last X (holding r) := logs_map _ (logs_hashed _ _)
theorem logs_cert (f : File) : Logs k last X (certified f) := by
  unfold certified verify recompute digest
  repeat' first
    | with_reducible_and_instances first
      | exact logs_pure _ | exact logs_ora _ | exact logs_holding _ | refine logs_bind ?_ fun _ => ?_
theorem logs_own (h : Party G) (r : Report) : Logs k last X (ownRecord k h r) := by
  unfold ownRecord
  repeat' first
    | with_reducible_and_instances first
      | exact logs_pure _ | exact logs_fail | exact logs_get | exact logs_key _ | exact logs_need _ | refine logs_bind ?_ fun _ => ?_
    | split
theorem logs_word (w : OperatorCall G) : Logs k last X (w.answer k) := by
  cases w
  all_goals unfold OperatorCall.answer
  all_goals repeat' first
    | with_reducible_and_instances first
      | exact logs_pure _ | exact logs_fail | exact logs_get | exact logs_key _ | exact logs_need _ | exact logs_hashed _ _
      | exact logs_cert _ | exact logs_own _ _ | exact logs_holding _ | exact logs_modify fun _ => rfl
      | refine logs_map _ ?_ | refine logs_bind ?_ fun _ => ?_
    | split

variable {d : Hosts G} {b : Lower k last} {l : List Point}
theorem wpRun_saying (w : OperatorCall G) {P : Option Unit → Hosts G × Lower k last × List Point → Prop}
    (u : WpR X (w.answer k) d fun r d' => ∀ l', SeenIn d l d' l' → P r (d', b, l')) : WpRun k last X (saying w) (d, b, l) P := by
  rintro r z' ⟨y, ⟨d₁, b₁, l₁⟩, m, e1, e2⟩
  subst e1 e2
  obtain ⟨m', e⟩ := path_lower_only k last X ((relayOnly_saying k w).1 d) m
  have hb : b₁ = b := e
  subst hb
  exact u _ _ m' l₁ (logs_word w d (b₁, l) _ _ (b₁, l₁) m)
theorem wpRun_hashing (s : String) (parts : List Bytes) {P : Bytes → Hosts G × Lower k last × List Point → Prop}
    (u : P (X.hashed s parts) (d, b, l ++ [Sum.inr (Fun.hash (encode (label s :: parts)))])) :
    WpRun k last X (hashing (G := G) s parts) (d, b, l) P := by
  unfold hashing
  rw [wpRun_map, wpRun_real]
  rintro r ⟨d', b', l'⟩ hg
  obtain ⟨rfl, rfl, rfl, rfl⟩ := gateRun_hash hg
  exact u
theorem wpRun_certRead (dd : Bytes) {P : Unit → Hosts G × Lower k last × List Point → Prop}
    (u : ∀ q, P () (d, b, l ++ q)) : WpRun k last X (certRead (G := G) dd) (d, b, l) P := by
  unfold certRead; split
  · split
    · rw [wpRun_map, wpRun_real]
      rintro r ⟨d', b', l'⟩ hg
      obtain ⟨-, rfl, rfl, rfl⟩ := gateRun_ora hg
      exact u _
    · rw [wpRun_pure]; simpa using u []
  · rw [wpRun_pure]; simpa using u []
theorem wpRun_approvalAt (n m : Bytes) {P : Unit → Hosts G × Lower k last × List Point → Prop}
    (u : P () (d, b, l ++ [approvalPt n m])) : WpRun k last X (approvalRead (G := G) n m) (d, b, l) P := by
  unfold approvalRead; rw [wpRun_map]; exact wpRun_hashing _ _ u
end

theorem key_apart {X : Tables} {hist asked : List Point} (hc : ¬ Collides X hist asked) {r r' : Report}
    (h : ∀ y ∈ keyLog X r, (Sum.inr (Fun.hash y) : Point) ∈ asked) (h' : ∀ y ∈ keyLog X r', (Sum.inr (Fun.hash y) : Point) ∈ asked)
    (e : X.keyHash r.rho r.t = X.keyHash r'.rho r'.t) : r.rho = r'.rho ∧ r.t = r'.t := by
  have e1 := hash_apart hc (h _ (List.mem_cons_self ..)) (List.mem_append_right _ (h' _ (List.mem_cons_self ..)))
    (List.ofFn_injective e)
  have e2 : [label "key", List.ofFn r.rho, packT r.t, X.imageOf r.rho r.t] =
      [label "key", List.ofFn r'.rho, packT r'.t, X.imageOf r'.rho r'.t] :=
    Code.encode_inj_of_lengths (by simp [packT_length]) e1
  simp only [List.cons.injEq, true_and] at e2
  exact ⟨List.ofFn_injective e2.1, packT_inj e2.2.1⟩

theorem approval_inj {n m n' m' : Bytes} (hn : n.length = 64) (hn' : n'.length = 64) (hm : m.length < 2 ^ 100)
    (hm' : m'.length < 2 ^ 100) (e : encode [label "approval", n, m] = encode [label "approval", n', m']) : n = n' ∧ m = m' := by
  rw [Code.encode_cons, Code.encode_cons (label "approval")] at e
  obtain ⟨e1, e2⟩ := encode_head (by rw [hn]; norm_num) (by rw [hn']; norm_num) (List.append_cancel_left e)
  exact ⟨e1, (encode_head hm hm' e2).1⟩

theorem approval_apart {B W : Type} {X : Tables} {hist asked : List Point} (hc : ¬ Collides X hist asked) {d : Hosts G}
    {h : Party G} {p : Proc G} {q : SignerQ B W} (hA : ApprovedTied X hist d h p q) {n m : Bytes} (hn : n.length = 64)
    (hm : m.length < 2 ^ 100) (ha : approvalPt n m ∈ asked) :
    ∀ x ∈ p.approved, X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [n, m] → x = (n, m) := by
  intro x hx e
  obtain ⟨e1, e2⟩ := approval_inj hn (hA.names x hx) hm (hA.lens x hx)
    (hash_apart hc ha (List.mem_append_left _ (hA.seen x hx)) e.symm)
  exact Prod.ext e1.symm e2.symm

theorem approved_of_apart {B W : Type} {X : Tables} {hist asked : List Point} (hc : ¬ Collides X hist asked) {d : Hosts G}
    {h : Party G} {p : Proc G} {q : SignerQ B W} (hA : ApprovedTied X hist d h p q) {n m : Bytes} (hn : n.length = 64)
    (hm : m.length < 2 ^ 100) (ha : approvalPt n m ∈ asked) (hq : (q.messages (X.hashOf "approval" [n, m])).isSome) :
    (n, m) ∈ p.approved := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨m₀, hm₀, e, -⟩ := hA.held _ v hv
  exact approval_apart hc hA hn hm ha _ hm₀ e.symm ▸ hm₀
end Refine.MoulinMajorityFull
