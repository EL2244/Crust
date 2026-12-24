import Refine.Nilas.Statement.Public
import Refine.Nilas.Witness.SeedControlProof
/-!
# A control for the game with the public signing call: the test of the context carries the claim

Here `other` runs the inner call `sign_any` on whatever the adversary names. The adversary asks two honest parties for a signature under the
context of vouches, on the statement for the key vector 0, and signs under that key. No party makes an Offer, approves a message or is
corrupted. Under the public call the same two requests give nothing and change nothing.
-/
noncomputable section
namespace Refine.Nilas.Public
open Aeneas Aeneas.Std Result Common Rust nilas Classical ShortLived.Witness
open Refine.Nilas.Code hiding host game chance
open Refine.Nilas.Seeded (Serves Takes)
variable {Y : Setting}

/-- The host of `Statement/Public.lean`, with the inner call in place of the public one. -/
def unguarded (X : Oracles → nilas.Ext) (O : Oracles) : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)
  | .other p ctx M, s => match s.parties[p]? with
    | some ⟨_, _, some id⟩ => if p ∉ s.corrupt then do
        let rnd ← sample (unif Coins)
        pure (match value (@certificate.Identity.sign_any (X O) id ctx M (arr 32#usize rnd)) with
          | some (.Ok σ) => (some (bytes σ.val), { s with coins := (p, rnd) :: s.coins })
          | some (.Err _) => (none, s)
          | none => (none, { s with broke := true }))
      else pure (none, s)
    | _ => pure (none, s)
  | x, s => Code.host X O x s
def act (x : Move Y) : Prog (Move Y) Move.Reply x.Reply := call x
/-- The adversary that asks for both vouches as other strings. -/
def asker (Y : Setting) : Adversary Y := fun i => do
  let L : Nilas.Committee Bytes := ⟨2, 2, 0, [i.2.getD 0 [], i.2.getD 1 []]⟩
  let h ← act (.point (.list L))
  let m := slice (Nilas.Vouch.bytes ⟨h, [1, 2], PK.of i.1 0, ⟨0, 0, []⟩⟩)
  let v₁ ← act (.other 0 (slice Nilas.vouchContext) m); let v₂ ← act (.other 1 (slice Nilas.vouchContext) m)
  let σ ← zeroSig (fun x => act (.point (.h x))) i.1 (Nilas.formatted [] [])
  pure ⟨slice (encodeList Y.set L), slice (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of i.1 0).encode ++
    (terms Witness.plainTerms).bytes ++ [v₁.getD [], v₂.getD []].flatten), 0#u64, slice [], slice [], [slice (Fips204.encodeSig σ)]⟩
/-- The run of this adversary against two parties under the host `H`. -/
def played (g : Y.Table) (a : Rho × Mat) (x₀ x₁ : Party) (H : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)) :
    PMF (Output × State) :=
  Common.fixed g ((asker Y (a, [x₀.key, x₁.key])).serve H ⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩)
/-- The string that both parties are asked to sign. -/
def asked (g : Y.Table) (a : Rho × Mat) (x₀ x₁ : Party) : Bytes := Nilas.formatted Nilas.vouchContext
  (Nilas.Vouch.bytes ⟨g (.list ⟨2, 2, 0, [x₀.key, x₁.key]⟩), [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩)
/-- **With no test of the context the code is broken**, under each identity scheme that serves (`Seeded.ControlLives` meets these premises), if
the two keys differ. On each path all calls return, and where both vouches are given the crate's verifier passes the forgery, which wins. Both are
given with the chance that Sign returns on this string under both keys, on fresh coins. No claim bounds this chance for FIPS 204 with bounded
loops, and `ContextLives` shows such a path. The adversary makes four calls of oracles and two other moves. -/
def ContextIsNeeded : Prop := ∀ (Y : Setting) (C : Outside Y), Y.T = 2 → Y.ids ≠ .MlDsa44 → Counted (asker Y) 4 2 0 1 ∧
  ∀ g a (x₀ x₁ : Party) i₀ i₁, let O := C.O g a
    let signs (i : certificate.Identity) (c : Coins) : Prop := (O.sign Y.set (bytes i.secret.val) (asked g a x₀ x₁) c).isSome
    x₀.id = some i₀ → x₁.id = some i₁ → i₀.set = Y.ids → i₁.set = Y.ids → Serves Y O i₀ → Serves Y O i₁ → x₀.key ≠ x₁.key →
    Takes C g a →
    (∀ r ∈ (played g a x₀ x₁ (unguarded C.X O)).support, r.2.broke = false ∧ r.2.corrupt = [] ∧ r.2.log = [] ∧ r.2.next = 0 ∧
      (r.2.coins.length = 2 → (∃ v, @verdict (C.X O) r.1 = some (some v)) ∧ @wins Y (C.X O) r.1 r.2)) ∧
    (played g a x₀ x₁ (unguarded C.X O)).map (·.2.coins.length = 2) =
      ((unif Coins).bind fun c₀ => (unif Coins).map fun c₁ => signs i₀ c₀ ∧ signs i₁ c₁) ∧
    ∀ r ∈ (played g a x₀ x₁ (host C.X O)).support, r.2 = ⟨[x₀, x₁], [], fun _ => none, 0, [], false, []⟩

open Aeneas.Std.WP
open Refine.Nilas.Seeded (seen forged_wins set_of)
set_option maxRecDepth 10000
variable {C : Outside Y} {g : Y.Table} {a : Rho × Mat} {α : Type} {s : State} {Q : α → State → Prop}
  {H : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)}
def Stops (g : Y.Table) (H : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)) (p : Prog (Move Y) Move.Reply α)
    (s : State) (Q : α → State → Prop) : Prop := ∀ v ∈ (Common.fixed g (p.serve H s)).support, Q v.1 v.2
theorem stops_pure {x : α} (h : Q x s) : Stops g H (pure x) s Q := fun v hv => by
  cases (PMF.mem_support_pure_iff _ _).1 hv; exact h
theorem run_act (x : Move Y) (k : x.Reply → Prog (Move Y) Move.Reply α) : Common.fixed g ((act x >>= k).serve H s) =
    (Common.fixed g (H x s)).bind fun v => Common.fixed g ((k v.1).serve H v.2) := by
  change Common.fixed g ((Prog.ask x k).serve _ s) = _
  simp only [Prog.serve, Code.fixed_bind]
theorem stops_act (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α}
    (h : ∀ v ∈ (Common.fixed g (H x s)).support, Stops g H (k v.1) v.2 Q) : Stops g H (act x >>= k) s Q := fun v hv => by
  rw [run_act] at hv
  obtain ⟨w, hw, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  exact h w hw v hv
theorem stops_map (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α} {β : Type} {l : PMF β} {F : β → x.Reply × State}
    (e : Common.fixed g (H x s) = l.map F) (h : ∀ c, Stops g H (k (F c).1) (F c).2 Q) : Stops g H (act x >>= k) s Q :=
  stops_act _ fun v hv => by
    obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ hv); exact h c
theorem stops_look (z : Nilas.Point Bytes Y.row.b) {k : z.Ans → Prog (Move Y) Move.Reply α}
    (e : Common.fixed g (H (.point z) s) = PMF.pure (g z, s)) (h : Stops g H (k (g z)) s Q) :
    Stops g H (act (.point z) >>= k) s Q := stops_act _ fun v hv => by
  rw [e] at hv; cases (PMF.mem_support_pure_iff _ _).1 hv; exact h
theorem context_bytes : bytes (slice Nilas.vouchContext).val = Nilas.vouchContext := slice_bytes (by decide)
/-- The end states of a run, seen through `f`, have the law `q`. -/
def Law (g : Y.Table) (H : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)) (p : Prog (Move Y) Move.Reply α)
    (s : State) (f : State → Prop) (q : PMF Prop) : Prop := (Common.fixed g (p.serve H s)).map (f ·.2) = q
theorem law_act (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α} {β : Type} {l : PMF β} {F : β → x.Reply × State} {f q}
    (e : Common.fixed g (H x s) = l.map F) (h : ∀ c, Law g H (k (F c).1) (F c).2 f (q c)) : Law g H (act x >>= k) s f (l.bind q) := by
  rw [Law, run_act, e, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext h)
theorem law_look (z : Nilas.Point Bytes Y.row.b) {k : z.Ans → Prog (Move Y) Move.Reply α} {f q}
    (e : Common.fixed g (H (.point z) s) = PMF.pure (g z, s)) (h : Law g H (k (g z)) s f q) : Law g H (act (.point z) >>= k) s f q := by
  rw [Law, run_act, e, PMF.pure_bind]; exact h
theorem law_pure {x : α} {f : State → Prop} {b : Prop} (h : f s ↔ b) : Law g H (pure x) s f (PMF.pure b) :=
  (PMF.pure_map _ _).trans (congrArg _ (propext h))
/-- The reply `σ` of party `p` on the coins `c`, with the state after it. -/
def after (s : State) (p : ℕ) (c : Coins) (σ : Option Bytes) : Option Bytes × State :=
  (σ, { s with coins := if σ.isSome then (p, c) :: s.coins else s.coins })
theorem vouched {p sd la id} {M : Slice U8} {m : Bytes} (hp : s.parties[p]? = some ⟨sd, la, some id⟩) (hc : p ∉ s.corrupt) (hi : id.set = Y.ids)
    (hm : Nilas.formatted Nilas.vouchContext (bytes M.val) = m) :
    Common.fixed g (unguarded C.X (C.O g a) (.other p (slice Nilas.vouchContext) M) s) =
      (unif Coins).map fun c => after s p c ((C.O g a).sign Y.set (bytes id.secret.val) m c) := by
  simp only [unguarded, hp, if_pos hc]
  refine congrArg (PMF.bind (unif Coins)) (funext fun rnd => congrArg PMF.pure ?_)
  obtain ⟨r, er, post⟩ := spec_imp_exists (identity_sign_any_spec (C.runs g a).1 id (slice Nilas.vouchContext) M (arr 32#usize rnd))
  have l : (slice Nilas.vouchContext).val.length ≤ 255 := by rw [← bytes_length, context_bytes]; decide
  rw [if_pos l, context_bytes, hi, hm, show Rust.fixed 32 (arr 32#usize rnd).val = rnd from fixed_arr 32#usize _] at post
  rw [value_ok er]
  beta_reduce
  generalize (C.O g a).sign Y.set (bytes id.secret.val) m rnd = σ at post ⊢
  rcases σ with _ | σ <;> rcases r with w | _
  exacts [post.elim, rfl, by obtain rfl : bytes w.val = σ := post; rfl, post.elim]
theorem refused {p} {M : Slice U8} : ∀ v ∈ (Common.fixed g (host C.X (C.O g a) (.other p (slice Nilas.vouchContext) M) s)).support,
    v.2 = s := fun v hv => by
  simp only [host] at hv
  split at hv
  · split_ifs at hv
    · cases (PMF.mem_support_pure_iff _ _).1 hv; rfl
    · obtain ⟨rnd, -, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
      have e := (PMF.mem_support_pure_iff _ _).1 hv
      rw [identity_sign_eq, if_pos (.inl context_bytes), value_ok rfl] at e
      rw [e]
  · cases (PMF.mem_support_pure_iff _ _).1 hv; rfl

theorem contextIsNeeded : ContextIsNeeded := fun Y C hT hi => by
  refine ⟨fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  iterate 3 repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · repeat first | exact le_rfl | intro _
  rintro g a ⟨s₀, l₀, _⟩ ⟨s₁, l₁, _⟩ i₀ i₁ O signs rfl rfl h₀ h₁ v₀ v₁ ne ht
  let s : State := ⟨[⟨s₀, l₀, some i₀⟩, ⟨s₁, l₁, some i₁⟩], [], fun _ => none, 0, [], false, []⟩
  have len (h : Dig) : (Nilas.Vouch.bytes ⟨h, [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩).length ≤ 2 ^ 32 - 1 := by
    simp [Nilas.Vouch.bytes, Nilas.Terms.bytes, Nilas.le, encode_len]
  have text : Nilas.formatted Nilas.vouchContext (bytes (slice (Nilas.Vouch.bytes ⟨g (.list ⟨2, 2, 0,
      [Party.key ⟨s₀, l₀, some i₀⟩, Party.key ⟨s₁, l₁, some i₁⟩]⟩), [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩)).val) = asked g a ⟨s₀, l₀, some i₀⟩ ⟨s₁, l₁, some i₁⟩ := by
    rw [slice_bytes (len _), asked]
  refine ⟨?_, ?_, ?_⟩
  · have enc : Encodable Y.set (b := Y.row.b) (.list ⟨2, 2, 0, [Party.key ⟨s₀, l₀, some i₀⟩, Party.key ⟨s₁, l₁, some i₁⟩]⟩) :=
      ⟨⟨le_rfl, le_rfl, (by decide : 2 ≤ 128), Nat.two_pow_pos 64, rfl⟩, fun k hk => by
        rcases List.mem_pair.1 hk with rfl | rfl
        exacts [v₀.1, v₁.1]⟩
    show Stops g (unguarded C.X O) _ s fun o t => t.broke = false ∧ t.corrupt = [] ∧ t.log = [] ∧ t.next = 0 ∧
      (t.coins.length = 2 → (∃ v, @verdict (C.X O) o = some (some v)) ∧ @wins Y (C.X O) o t)
    refine stops_look _ rfl (stops_map _ (vouched (C := C) (p := 0) rfl List.not_mem_nil h₀ text) fun c₀ =>
      stops_map _ (vouched (C := C) (p := 1) rfl List.not_mem_nil h₁ text) fun c₁ => ?_)
    have p₀ := fun m => v₀.2 m c₀
    have p₁ := fun m => v₁.2 m c₁
    rw [h₀] at p₀; rw [h₁] at p₁
    refine stops_look (.h _) rfl (stops_look (.h _) rfl (stops_look (.h _) rfl (stops_pure ⟨rfl, rfl, rfl, rfl, ?_⟩)))
    generalize e₀ : (C.O g a).sign Y.set (bytes i₀.secret.val) _ c₀ = σ₀
    generalize e₁ : (C.O g a).sign Y.set (bytes i₁.secret.val) _ c₁ = σ₁
    rcases σ₀ with _ | σ₀ <;> rcases σ₁ with _ | σ₁ <;> intro two <;> try cases two
    replace p₀ := p₀ _ _ e₀; replace p₁ := p₁ _ _ e₁
    refine forged_wins (x := ⟨s₀, l₀, some i₀⟩) (x' := ⟨s₁, l₁, some i₁⟩) hT (set_of hi) v₀.1 v₁.1 ne ht (fun e c => ?_) rfl rfl rfl
    rewrite [show seen C g a (.list ⟨2, 2, 0, [Party.key ⟨s₀, l₀, some i₀⟩, Party.key ⟨s₁, l₁, some i₁⟩]⟩) = g _ from C.tables g a _ enc]
    rewrite [asked] at p₀ p₁
    rcases List.mem_pair.1 c with rfl | rfl
    exacts [p₀, p₁]
  · show Law g (unguarded C.X O) _ s (·.coins.length = 2) ((unif Coins).bind fun c₀ => (unif Coins).bind fun c₁ =>
      PMF.pure (signs i₀ c₀ ∧ signs i₁ c₁))
    refine law_look _ rfl (law_act _ (vouched (C := C) (p := 0) rfl List.not_mem_nil h₀ text) fun c₀ =>
      law_act _ (vouched (C := C) (p := 1) rfl List.not_mem_nil h₁ text) fun c₁ =>
        law_look (.h _) rfl (law_look (.h _) rfl (law_look (.h _) rfl (law_pure ?_))))
    have both (σ₀ σ₁ : Option Bytes) : (after (after s 0 c₀ σ₀).2 1 c₁ σ₁).2.coins.length = 2 ↔ σ₀.isSome ∧ σ₁.isSome := by
      cases σ₀ <;> cases σ₁ <;> simp [after, s]
    exact both _ _
  · show Stops g (host C.X O) _ s fun _ t => t = s
    refine stops_look _ rfl (stops_act _ fun w hw => ?_)
    rw [refused (C := C) w hw]
    refine stops_act _ fun w hw => ?_
    rw [refused (C := C) w hw]
    exact stops_look (.h _) rfl (stops_look (.h _) rfl (stops_look (.h _) rfl (stops_pure rfl)))
end Refine.Nilas.Public
