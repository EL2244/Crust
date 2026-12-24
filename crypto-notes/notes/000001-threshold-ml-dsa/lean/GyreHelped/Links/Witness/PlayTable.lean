import GyreHelped.Links.Witness.PlayPath
import GyreHelped.Engine.Witness.RunPlan
/-! # The table of the honest path

On the table `flat` keys, MACs, digests, nonces, masks, pads and `G` are zero, each coin is one value off the nodes, and
streams, keys `Kᵢ` and blinds are those of an ideal table `ω`, where all signing batches read one dealing. Here are the calls of
the parties' code on that table. -/
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open GyreHelped.Engine.Witness (offNode)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ}

section Loops
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {h : (x : Q) → σ → R x × σ} {s : σ}
theorem exec_each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (e : ∀ i, exec h (f i) s = (v i, s)) :
    exec h (each n f) s = (v, s) := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih =>
    rw [each_succ, exec_bind, e 0, exec_bind, ih (v := fun i => v i.succ) fun i => e i.succ]
    exact Prod.ext (Fin.cons_self_tail v) rfl
theorem exec_eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {v : ι → α} (e : ∀ i, exec h (f i) s = (v i, s)) :
    exec h (eachOf f) s = (v, s) := by
  rw [eachOf, exec_map, exec_each (v := fun k => v ((Fintype.equivFin ι).symm k)) fun _ => e _]; simp
theorem exec_mapM {f : β → Prog Q R α} {v : β → α} (e : ∀ i, exec h (f i) s = (v i, s)) (l : List β) :
    exec h (l.mapM f) s = (l.map v, s) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.mapM_cons, exec_bind, e, exec_bind, ih]; rfl
theorem eval_eachOf (g : (z : Z) → V z) {ι : Type} [Fintype ι] (f : ι → Prog Z V α) : eval g (eachOf f) = fun i => eval g (f i) := by
  rw [eachOf, eval_map, eval_each]; simp
end Loops

variable (z : Seeds p L κ S) (ω : Table p L) (r₀ : Run p) (d₀ : Dealing p)
/-- The values under the key of `a` and `b`. -/
def valueAt (a b : Party p) : (y : Value p) → y.Out L
  | .deal _ k => fun x => ω.1 (r₀, d₀, k, role a, role b, x)
  | .keyDeal r k => fun x => ω.1 (r, .inr (), k, role a, role b, x)
  | .key r => (holderOf (role a)).elim 0 (ω.key r)
  | .blind r => (role a).helper.elim 0 (ω.blind r)
  | .handoff .. | .pad1 _ | .pad2 _ | .pad3 _ | .draw _ => 0
/-- The table. -/
def flat : Choice p L κ S where
  z := z
  own := 0
  raw | .pair .. | .link .. | .tag .. => (0 : Key) | .nonce .. => (0 : Digest) | .use _ a b y => valueAt ω r₀ d₀ a b y
  plain | .hash _ => (0 : Digest) | .coin .. => offNode | .lock .. => (0 : Fin 640 → Fq)
/-- Party `a` is linked in run `r`. -/
def Up (B : Wires p L κ) (r : Run p) (a : Role p) : Prop := ∃ l k, B.1 r (party a) = .linked l k
variable {z ω r₀ d₀} {B : Wires p L κ}
theorem party_mem (a : Role p) : party a ∈ (net p L).members := mem_image_of_mem _ (mem_univ a)
theorem op_links (C : Choice p L κ S) (x) : exec (op C) (links x) B = eval C.below (Net.real C.pub C.own x B) := rfl
theorem op_hash (x) : exec (op (flat z ω r₀ d₀)) (hash x) B = (0, B) := rfl
theorem op_coin (d t) : exec (op (flat z ω r₀ d₀)) (ask (.coin d t)) B = (offNode, B) := rfl
theorem op_signal (x) : exec (op (flat z ω r₀ d₀)) (signal x) B = (x.own, B) := rfl
theorem op_use {r a} (h : Up B r a) (b) (out : Bool) (y) : exec (op (flat z ω r₀ d₀)) (use r a b out y) B =
    (valueAt ω r₀ d₀ (party (if out then a else b)) (party (if out then b else a)) y, B) := by
  obtain ⟨l, k, e⟩ := h
  refine (op_links _ _).trans ?_
  simp only [Net.real, Net.Ends.key, e]
  erw [if_pos (party_mem b)]
  cases out <;> rfl
theorem op_tag (r a b t) : exec (op (flat z ω r₀ d₀)) (tag r a b t) B = (0, B) := by
  rw [tag, op_links]
  simp only [Net.real, eval_map]
  cases B.1.key r (party a) (party b) (.inr t) <;> rfl
theorem op_nonce (r a x) : exec (op (flat z ω r₀ d₀)) (links (.nonce r a x)) B = (0, B) := by
  rw [op_links]
  simp only [Net.real]
  split <;> rfl
theorem op_test {r a} (h : Up B r a) (T t) : exec (op (flat z ω r₀ d₀)) (links (.test r (party a) T t 0)) B = (True, B) := by
  obtain ⟨l, k, e⟩ := h
  rw [op_links]
  simp only [Net.real, e, if_true, eval_bind, eval_pure, eval_eachOf]
  refine Prod.ext (eq_true (sum_eq_zero fun c _ => ?_).symm) rfl
  split
  · cases B.1.key r (party a) c (.inr (t c)) <;> rfl
  · rfl
theorem op_tested {r a} (h : Up B r a) (t) : exec (op (flat z ω r₀ d₀)) (tested r a t 0) B = (True, B) := by
  rw [tested, exec_map, exec_each (v := fun _ => True) fun b => by split; exacts [rfl, op_test h ..]]
  simp
/-- The streams that the table gives. -/
def streamsOf (ω : Table p L) (r : Run p) (d : Dealing p) (key : Prop) (k : ℕ) (a : Role p) (out : Bool) (b : Role p) : ℕ → Fq :=
  if b.isLeft ∨ key ∧ k = 0 ∧ p.settingA = false then (if out then ω.streams r d k a b else ω.streams r d k b a) else 0
theorem role_party {a : Role p} (h : a.isLeft ∨ p.settingA = false) : role (party a) = a := by
  cases a with
  | inl a => simp [role, party]
  | inr i => simp [role, party, keyDealer, h.resolve_left (by simp)]
theorem op_streams {r a d rid} (h : Up B r a) (ha : a.isLeft ∨ p.settingA = false)
    (hd : rid = none ∧ d = .inr () ∨ rid ≠ none ∧ r = r₀ ∧ d = d₀) (k out) :
    exec (op (flat z ω r₀ d₀)) (streams (fun _ => True) r rid k a out) B = (streamsOf ω r d (rid = none) k a out, B) := by
  unfold streams
  split
  · next hk =>
    refine exec_eachOf fun b => ?_
    simp only [true_and, streamsOf]
    split
    · next hb =>
      have hb' := role_party (hb.imp id fun e => e.2.2)
      have ha' := role_party ha
      rcases hd with ⟨rfl, rfl⟩ | ⟨ne, rfl, rfl⟩
      · simp only [exec_map, op_use h]
        refine Prod.ext (funext fun x => ?_) rfl
        cases out <;> simp [stream, valueAt, ha', hb', Table.streams, hk]
      · obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 ne
        simp only [exec_map, op_use h]
        refine Prod.ext (funext fun x => ?_) rfl
        cases out <;> simp [stream, valueAt, ha', hb', Table.streams, hk]
    · rfl
  · next hk =>
    refine Prod.ext (funext fun b => funext fun x => ?_) rfl
    show 0 = streamsOf ω r d (rid = none) k a out b x
    rw [streamsOf]
    split
    · cases out <;> simp [Table.streams, hk]
    · rfl

variable (z) in
/-- The ciphertext that reaches `a` from `b`: that of their link. -/
def carried (σ : Fin S) (fresh : Bool) (a b : Party p) : κ.CT :=
  ((net p L).link σ fresh b a).elim (κ.encaps (z.keys (none, a)).1).support_nonempty.some.1 fun x => (z.links x).1
variable (z) in
/-- The three steps of the links of party `x` in the run numbered `σ`, with each message delivered as it was sent. -/
def linkUp (σ : Fin S) (x : Role p) (r : Run p) : List (Move p L κ) :=
  [.first x r fun a => (z.keys (none, a)).1, .second x r (fun a => (z.keys (some σ, a)).1) (carried z σ false (party x)),
    .third x r (carried z σ true (party x)) 0]
theorem put_self {B : (net p L).Ends κ} {r a e} : B.put r a e r a = e := by simp [Net.Ends.put]
theorem put_put {B : (net p L).Ends κ} {r a e e'} : (B.put r a e).put r a e' = B.put r a e' := by simp [Net.Ends.put]
theorem enter_first (N : Net) {l : List N.R} {r} (h : l = [] ∨ l = [r]) : N.enter l r = [r] := by
  rcases h with rfl | rfl <;> simp [Net.enter]
theorem slot_first (N : Net) (hS : 0 < S) (r : N.R) : N.slot S [r] r = some ⟨0, hS⟩ := by simp [Net.slot, hS]
/-- An honest party links in the first run, and its process of key generation begins. -/
theorem follow_linkUp (hS : 0 < S) {cap H E sl} {s : State p L} {x} {r : Run p} (hx : party x ∈ (net p L).honest)
    (hB : B.1 r (party x) = .idle) (hl : B.2 = [] ∨ B.2 = [r]) (hA : p.settingA = true → x.isLeft) (hc : s.keys.length < cap) : ∃ l k,
    follow (flat z ω r₀ d₀) cap H E sl (linkUp z ⟨0, hS⟩ x r) (s, B) =
      ({ s with keys := s.keys ++ [⟨.start x r 0 (fun _ => 0, 0), 0, 0, 0, none, none, 0, []⟩] },
        B.1.put r (party x) (.linked l k), [r]) := by
  obtain ⟨B, l₀⟩ := B
  replace hB : B r (party x) = .idle := hB
  have en : (net p L).enter l₀ r = [r] := enter_first _ hl
  have sl₀ : (net p L).slot S [r] r = some ⟨0, hS⟩ := slot_first (net p L) hS r
  have e1 (C : Choice p L κ S) (keys) : ∃ v, (exec (op C) (links (.first r (party x) keys)) (B, l₀)).2 =
      (B.put r (party x) (.first v), [r]) := by
    rw [op_links]; simp only [Net.real]; erw [hB, en, sl₀]; dsimp only; erw [if_pos hx]; simp only [eval_bind, eval_pure]; exact ⟨_, rfl⟩
  have e2 (C : Choice p L κ S) (B : (net p L).Ends κ) (v f c) (h : B r (party x) = .first v) : ∃ l n t,
      (exec (op C) (links (.second r (party x) f c)) (B, [r])).2 = (B.put r (party x) (.second l n f t), [r]) := by
    rw [op_links]; simp only [Net.real]; erw [h, sl₀]; simp only [eval_bind, eval_pure]; exact ⟨_, _, _, rfl⟩
  have e3 (B : (net p L).Ends κ) (l n f t c) (h : B r (party x) = .second l n f t) : ∃ k,
      exec (op (flat z ω r₀ d₀)) (links (.third r (party x) c 0)) (B, [r]) = (true, B.put r (party x) (.linked l k), [r]) := by
    rw [op_links]; simp only [Net.real]; erw [h, sl₀]; simp only [eval_bind]
    rw [if_pos]
    · simp only [eval_bind, eval_pure]; exact ⟨_, rfl⟩
    · intro c y hy
      simp only [Net.peers, eval_eachOf] at hy
      split at hy
      · simp only [eval_map] at hy; cases hy; rfl
      · cases hy
  obtain ⟨v, h1⟩ := e1 (flat z ω r₀ d₀) fun a => (z.keys (none, a)).1
  obtain ⟨l, n, t, h2⟩ := e2 (flat z ω r₀ d₀) (B.put r (party x) (.first v)) v (fun a => (z.keys (some ⟨0, hS⟩, a)).1)
    (carried z ⟨0, hS⟩ false (party x)) put_self
  obtain ⟨k, h3⟩ := e3 (B.put r (party x) (.second l n (fun a => (z.keys (some ⟨0, hS⟩, a)).1) t)) l n _ t
    (carried z ⟨0, hS⟩ true (party x)) put_self
  refine ⟨l, k, ?_⟩
  have s1 (C : Choice p L κ S) (u : Both p L κ) (k) : (step C cap H E sl (.first x r k) u).2 =
      (u.1, (exec (op C) (links (.first r (party x) k)) u.2).2) := by
    simp only [step, answerWith]; erw [exec_map]; rfl
  have s2 (C : Choice p L κ S) (u : Both p L κ) (k c) : (step C cap H E sl (.second x r k c) u).2 =
      (u.1, (exec (op C) (links (.second r (party x) k c)) u.2).2) := by
    simp only [step, answerWith]; erw [exec_map]; rfl
  simp only [follow, linkUp, List.foldl, s1, s2]
  erw [h1, h2, put_put]
  simp only [step, answerWith, if_pos (And.intro hA hc)]
  erw [exec_bind, h3]
  simp only [if_true]
  erw [put_put]
  rfl
end GyreHelped.Links.Witness
