import Sylvanite.Solution.Clients
import Sylvanite.Proof.Math.Protocol.Omu.Queries
import Sylvanite.Proof.HeadlineTokens
import Sylvanite.Witness.IndServer
/-! The hypotheses of `client` hold for the library's default limits with outputs shown, the bound that they give, and a run
with the server of the suite that meets them and ends with all outputs shown. -/
open Aeneas Aeneas.Std ENNReal sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped.Defaults
open Final hiding Bytes
open Final.Model Impl Impl.Code Tok Tok.Engine holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {α : Type} (g : Config)

/-- `Limits::default()` of code/sylvanite/src/client.rs. -/
abbrev usual (code : U8) (trusted : Bool) : Config := ⟨code, 8#u64, 2#u64, 86400#u64, trusted⟩

/-- Two new clients can be exchanged. -/
theorem level {K St} (code trusted v js) :
    Level (usual code trusted) v js (({} : Client K St).peek (usual code trusted)) (({} : Client K St).peek (usual code trusted)) := by
  have : word (.new _) 1 = 0 := rfl
  simp [Level, Client.peek, this, Stage.forget]

/-- The simulator answers every call on an open object, so a panic of the code counts in the distance. -/
theorem keeper_answers {D Leak} (sh short c e l x j) :
    (serve (M := M) (D := D) (Leak := Leak) g sh short c e l x j).Ends (·.1.2.isSome) := by
  have m {β γ} (a : Sim M D Leak β) (f : β → Shown × γ) (h : ∀ y, (f y).1.2.isSome) : (f <$> a).Ends (·.1.2.isSome) := by
    rw [map_eq_pure_bind]; exact Comp.Ends.bind' _ fun y => .pure _ (h y)
  cases c <;> simp only [serve] <;> repeat' first
    | exact .pure _ rfl | exact m _ _ fun _ => rfl | refine Comp.Ends.bind' _ fun _ => ?_ | split

/-- The calls of the OPRF that a query of the exchange game may cause. -/
def callsT : Turned → List (Cli Unit) | .wire q => calls q | _ => []

theorem turned_hashes (bit q s) : Model.Hashes (turned (M := M) g bit q s) 0 := by
  have c q {n} (_ : True) : Model.Hashes (call (M := M) (RG := Wire.Ans) q) n := (Hashes.call q).mono (Nat.zero_le _)
  rcases q with (⟨m, i⟩ | _ | _ | _) | _ | _ | _ <;> rcases s with _ | w <;> simp only [turned] <;>
    repeat' first
      | exact Comp.Cost.pure .. | exact Comp.Cost.map (c _ trivial) _ | refine Hashes.bind (n := 0) (m := 0) (c _ trivial) fun _ => ?_ | split

/-- A query counts as one call at most. -/
theorem calls_once (q) : (calls q).length ≤ 1 := by
  unfold calls; split <;> simp

theorem calls_name (m m' i) : calls (.step m i) = calls (.step m' i) := by
  rcases i with _ | _ | ⟨_, c, _⟩ | _ | _ | _ <;> first | rfl | cases c <;> rfl

theorem turned_calls (bit) (f : Cli Unit → ℕ) (q s) :
    Model.Calls (turned (M := M) g bit q s) (fun q => ((calls q).map f).sum) ((callsT q).map f).sum := by
  have c q {n} (h : ((calls q).map f).sum ≤ n) : Model.Calls (call (M := M) (RG := Wire.Ans) q) (fun q => ((calls q).map f).sum) n :=
    (Calls.call _ q).mono h
  rcases q with (⟨m, i⟩ | _ | _ | _) | _ | _ | _ <;> rcases s with _ | w <;> simp only [turned, callsT] <;>
    repeat' first
      | exact Comp.Cost.pure .. | exact Comp.Cost.map (c _ le_rfl) _ | exact Comp.Cost.map (c _ (by rw [calls_name _ m])) _
      | exact (Calls.bind (m := 0) (c _ le_rfl) fun _ => Calls.map (c _ le_rfl) _).mono (Nat.add_zero _).le
      | refine (Calls.bind (n := 0) (c _ le_rfl) fun _ => ?_).mono (Nat.zero_add _).le | split

/-- Counts what `outside` counts, and requests to hide clients from number `u` on. -/
def strays (len u w W : ℕ) : Turned → ℕ
  | .wire q => outside len u w W q
  | .hide n n' .. => if n < u ∧ n' < u then 0 else 1
  | _ => 0

def Inside (u : ℕ) (s : Option Window) : Prop := ∀ x ∈ s, x.n < u ∧ x.n' < u

theorem turned_inside (bit u w W q s) (hq : strays g.period.val u w W q = 0) (hs : Inside u s) :
    (turned (M := M) g bit q s).Ends (Inside u ·.2) := by
  have e {β γ} (c : M.Adv Wire Wire.Ans β) (f : β → γ × Option Window) (h : ∀ a, Inside u (f a).2) : (f <$> c).Ends (Inside u ·.2) := by
    rw [map_eq_pure_bind]; exact Comp.Ends.bind' _ fun a => .pure _ (h a)
  rcases q with (⟨m, i⟩ | _ | _ | _) | _ | _ | _ <;> rcases s with _ | x <;> simp only [turned] <;>
    repeat' first
      | exact .pure _ hs | exact e _ _ fun _ => hs | refine Comp.Ends.bind' _ fun _ => ?_ | split
      | exact .pure _ (by rintro _ ⟨⟩; exact hs x rfl)
      | exact .pure _ (by rintro _ ⟨⟩; by_contra c; simp only [strays, if_neg c] at hq; omega)

theorem turned_outside (bit u w W q s) (hq : strays g.period.val u w W q = 0) (hs : Inside u s) :
    Model.Calls (turned (M := M) g bit q s) (outside g.period.val u w W) 0 := by
  have c q {n} (h : outside g.period.val u w W q ≤ n) : Model.Calls (call (M := M) (RG := Wire.Ans) q) (outside g.period.val u w W) n :=
    (Calls.call _ q).mono h
  have o (m m' i) (h : outside g.period.val u w W (.step m i) = 0) (h' : m' < u) : outside g.period.val u w W (.step m' i) ≤ 0 := by
    simp only [outside, if_neg h'.not_ge] at h ⊢
    split at h; exacts [by omega, h.le]
  have t (x : Window) (m) (h : x.has m) (hs : Inside u (some x)) : Equiv.swap x.n x.n' m < u := by
    have := hs x rfl
    rcases h with rfl | rfl <;> simp [this]
  rcases q with (⟨m, i⟩ | _ | _ | _) | _ | _ | _ <;> rcases s with _ | x <;> simp only [turned] <;>
    repeat' first
      | exact Comp.Cost.pure .. | refine Comp.Cost.map (c _ ?_) _ | refine Calls.bind (n := 0) (m := 0) (c _ ?_) fun _ => ?_ | split
  all_goals first
    | exact le_rfl | exact hq.le | exact o _ _ _ hq (hs _ rfl).1 | exact o _ _ _ hq (hs _ rfl).2
    | exact o _ _ _ hq (t _ _ (not_not.1 ‹_›) hs) | simp [outside, hs x rfl]

theorem exchanged_outside (bit) {u w W} {A : M.Adv Turned Turned.Ans α} (h : Model.Calls A (strays g.period.val u w W) 0) :
    Model.Calls (exchanged g bit A) (outside g.period.val u w W) 0 := by
  refine Calls.map ?_ _
  suffices ∀ s, Inside u s → Model.Calls (wrap (turned g bit) A s) (outside g.period.val u w W) 0 from this _ nofun
  simp only [wrap_eq]
  induction A with
  | pure a => exact fun _ _ => Comp.Cost.pure ..
  | sample p k ih => exact fun s hs => .sample _ _ _ fun b => ih b (h.of_sample b) s hs
  | query q k ih =>
    intro s hs
    have := h.of_query
    have l r := ih r ((this.2 r).mono (by omega))
    rw [Comp.sim_query]
    rcases q with q | q
    · exact Comp.Cost.bind_ends (n := 0) (m := 0) (P := (Inside u ·.2)) (Comp.Cost.map (Comp.Cost.ask ..) _)
        (by simp only [Model.wrapH, map_eq_pure_bind]; exact Comp.Ends.bind' _ fun _ => .pure _ hs) fun o ho => l o.1 o.2 ho
    · have z : strays g.period.val u w W q = 0 := Nat.le_zero.1 this.1
      exact Comp.Cost.bind_ends (n := 0) (m := 0) (turned_outside g bit u w W q s z hs) (turned_inside g bit u w W q s z hs)
        fun o ho => l o.1 o.2 ho

/-- The game adds no hash calls and no calls of the OPRF. -/
theorem exchanged_within {M : Model Final.Bytes (Sylvanite.Bridge.RB Final.Bytes Block)} (bit) {A : M.Adv Turned Turned.Ans α} {n} (h : Within A (fun _ => []) callsT n) :
    Within (exchanged g bit A) (fun _ => []) calls n := by
  have z k : Model.Calls (exchanged g bit A) (fun _ => 0) k := (Calls.zero _).mono (Nat.zero_le _)
  have c f k (h : Model.Calls A (fun q => ((callsT q).map f).sum) k) :
    Model.Calls (exchanged g bit A) (fun q => ((calls q).map f).sum) k := (Calls.wrap (turned_calls g bit f) h _).map _
  exact ⟨(Hashes.wrap (w := fun _ => 0) (turned_hashes g bit) h.hash (Calls.zero _) _).map _, z _, z _, z _, z _, z _, z _, z _,
    c _ _ h.load, c _ _ h.start, c _ _ h.finish⟩

/-- `2 ^ a` hash calls, `2 ^ 20` calls each of load, start and finish, and no server call. -/
abbrev counts (a : ℕ) : Count := ⟨2 ^ a, 0, 0, 0, 0, 0, 0, 0, 2 ^ 20, 2 ^ 20, 2 ^ 20⟩

theorem admitted (code trusted) : let g := usual code trusted
    g.limit.val ≤ 1024 ∧ g.burst ≤ g.limit ∧ 0 < g.period.val :=
  show (8#u64).val ≤ 1024 ∧ 2#u64 ≤ 8#u64 ∧ 0 < (86400#u64).val by decide

/-- What `Hides` gives for two clients with these limits within two periods, so for any 24 hours, with outputs shown. -/
theorem pair {Z : Hashed M} {T K St Sk E : Type} {I : Z.Ω → sylvanite_core.scheme.Scheme T K St Sk E} {code} {Leak} {S : Scheme Q R Leak}
    {X : S.ClientSim} {short ideal ok work ε slack tries} {v : Prop} (H : Hides Z I code X short ideal ok work ε slack v tries) (hv : v)
    (trusted w) (n : Count) (N T : ℕ) : let g := usual code trusted
    let n' := { n with hash := n.hash + 2 ^ 30 * n.load }
    let bound := tries 48 + ε n.start n' T + ε 0 n' T + slack (2 * N)
    let fit A := ok A n N ∧ Model.Calls A (outside 86400 2 w 2) 0
    work n' + 48 ≤ T → ∃ sh,
      (∀ A, fit A → gap (game Z I g true A) (ideal true (Ideal.play true X.one (keeper g sh short) g A)) ≤ bound) ∧
      (∀ A, (∀ b, fit (exchanged g b A)) → gap (game Z I g true (exchanged g false A)) (game Z I g true (exchanged g true A)) ≤ 2 * bound) ∧
      ∀ (Y : Keeper M X.Dev Leak) (A : M.Adv Turned Turned.Ans Bool),
        Ideal.play true X.one Y g (exchanged g false A) = Ideal.play true X.one Y g (exchanged g true A) := by
  intro g n' bound fit t
  obtain ⟨a₁, a₂, a₃⟩ := admitted code trusted
  obtain ⟨sh, -, H⟩ := H g rfl a₁ a₂ a₃
  obtain ⟨h₁, h₂, h₃⟩ := H true (fun _ => hv) 2 w 2
  exact ⟨sh, fun A f => h₁ A (n, N, T) ⟨f.1, t, fun _ => f.2⟩, fun A f => h₃ A (n, N, T) fun b => ⟨(f b).1, t, fun _ => (f b).2⟩,
    h₂.exchange _ _⟩

set_option maxRecDepth 8000
set_option exponentiation.threshold 500

/-- Two clients of a verifiable suite with the default limits, within two periods, so for any 24 hours, outputs shown: an adversary within
`counts 128` finds the exchange with advantage at most 2^-32. -/
theorem pair_rom (s : SuiteId) (v : s.verifiable = true) (h : ∀ O, Hashing O) (trusted w) (A : Rom.Adv Turned Turned.Ans Bool)
    (c : Within A (fun _ => []) callsT (counts 128)) (o : Model.Calls A (strays 86400 2 w 2) 0) :
    let g := usual s.rust.id trusted
    let real := game (sliced .rom) (fun O => letI := h O; Impl.Scheme.plain) g true
    gap (real (exchanged g false A)) (real (exchanged g true A)) ≤ 1 / 2 ^ 32 := by
  intro g real
  obtain ⟨-, -, H, -⟩ := pair ((Claim.client s).1 h) v trusted w (counts 128) 0 (2 ^ 129) (by norm_num [Count.work])
  refine (H A fun b => ⟨exchanged_within g b c, exchanged_outside g b o⟩).trans ?_
  simp only [Numbers.client]
  cases s <;> cases v
  all_goals
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_natCast, toReal_ofNat, toReal_one, toReal_zero,
      SuiteId.e, SuiteId.simBits]
    norm_num

/-- The bound of `pair_rom` against quantum queries, for an adversary within `counts 64`. -/
theorem pair_qrom (s : SuiteId) (v : s.verifiable = true) (Y) (h : ∀ O, Hashing O) (trusted w) (A : (Qrom Y).Adv Turned Turned.Ans Bool)
    (c : Within A (fun _ => []) callsT (counts 64)) (o : Model.Calls A (strays 86400 2 w 2) 0) :
    let g := usual s.rust.id trusted
    let real := game (M := Qrom Y) (sliced (Slices.rom.extend ..)) (fun O => letI := h O; Impl.Scheme.plain) g true
    gap (real (exchanged g false A)) (real (exchanged g true A)) ≤ 1 / 2 ^ 32 := by
  intro g real
  obtain ⟨-, -, H, -⟩ := pair ((Claim.client s).2 Y h) v trusted w (counts 64) 0 (2 ^ 65) (by norm_num [Count.work])
  refine (H A fun b => ⟨exchanged_within g b c, exchanged_outside g b o⟩).trans ?_
  simp only [Numbers.qsessions, Numbers.qtries]
  cases s <;> cases v
  all_goals
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_natCast, toReal_ofNat, toReal_one, toReal_zero,
      SuiteId.e, SuiteId.simBits, Count.light]
    norm_num

/-! ### An adversary within these counts -/

/-- A string as a vector; the strings of the scheme are shorter than 2^20 bytes. -/
def vec (x : Bytes) : V := .from ((Final.cut x).map (⟨·⟩)) (by unfold Final.cut; split <;> scalar_tac)
theorem b_vec (x) : b (vec x) = Final.cut x := by simp [b, vec, bytesV, Function.comp_def]

def granted (ok : Bool) (k : M.Adv Turned Turned.Ans (Option α)) : M.Adv Turned Turned.Ans (Option α) := if ok then k else pure none
def strings : Shown → Option (List Bytes) | (_, some (.ok y)) => some y | _ => none

/-- One step; the run ends if it fails or is refused. -/
def next (n : ℕ) (i : In) (k : List Bytes → M.Adv Turned Turned.Ans (Option α)) : M.Adv Turned Turned.Ans (Option α) := do
  let a ← call (RG := Turned.Ans) (.wire (.step n i))
  (a.bind strings).elim (pure none) k

/-- One session on the hidden object under the name of client `n`; `ans` computes the server's response. -/
def session (pk tag : V) (ans : Bytes → Comp Q R Bytes) (e : Host) (n : ℕ) (k : Bytes × Bytes → M.Adv Turned Turned.Ans (Option α)) : M.Adv Turned Turned.Ans (Option α) :=
  next n (.open 0) fun _ => next n (.on 0 (.Validate pk) e) fun _ => next n (.on 0 (.Blind 0#u64 tag (.new _) 0#u64) e) fun req => do
  let p ← alone (hon (ans req.flatten))
  next n (.on 0 (.Finalize 0#u64 (vec p) 0#u64) e) fun _ => k (req.flatten, p)

/-- A whole exchange. The adversary makes a key with `mk`, has it validated and listed, gives the inputs, and runs both sessions, each
after a move of the clocks, with responses from `ans`. It returns its key, the requests, its responses and the outputs of both clients. -/
def whole {K} (mk : Comp Q R (Option (K × Bytes × Bytes))) (ans : K → Bytes → Comp Q R Bytes) (x x' : alloc.vec.Vec V) (now now' : U64)
    (tag : V) (e : Host) : M.Adv Turned Turned.Ans (Option (((K × Bytes) × (Bytes × Bytes) × Bytes × Bytes) × List Bytes × List Bytes)) := do
  let o ← alone (hon mk)
  o.elim (pure none) fun (k, pk, r) => do
  let ok ← call (RG := Turned.Ans) (.wire (.ask (.vouch (vec pk) (vec r))))
  granted (ok.getD false) do
  let ok ← call (RG := Turned.Ans) (.wire (.ask (.publish (.from [vec r] (by scalar_tac)))))
  granted (ok.getD false) do
  let ok ← call (RG := Turned.Ans) (.hide 0 1 0 [0])
  granted ok do
  let _ ← call (RG := Turned.Ans) (.give 0#u64 x x')
  next 0 (.clock now) fun _ => session (vec pk) tag (ans k) e 0 fun req =>
  next 0 (.clock now') fun _ => session (vec pk) tag (ans k) e 1 fun req' => do
  let y ← call (RG := Turned.Ans) (.both 0#u64)
  pure (y.bind fun y => (strings y.1).bind fun u => (strings y.2).map ((((k, pk), req, req'), u, ·)))

/-- The run came to its end and showed `n` outputs of each client. -/
def ended {β} (n : ℕ) (o : Option (β × List Bytes × List Bytes)) : Bool := o.any fun o => o.2.1.length = n ∧ o.2.2.length = n

theorem cost_whole {K} {mk : Comp Q R (Option (K × _))} {ans x x' now now' tag e W a a' c w}
    (hm : (alone (hon mk) : M.Adv _ Turned.Ans _).Cost W a) (ha : ∀ k r, (alone (hon (ans k r)) : M.Adv _ Turned.Ans _).Cost W a')
    (hc : ∀ q, strays 86400 2 w 2 q = 0 → W (.inr q) ≤ c) (l : outside 86400 2 w 2 (.step 0 (.clock now)) = 0)
    (u : outside 86400 2 w 2 (.step 0 (.clock now')) = 0) :
    (whole (M := M) mk ans x x' now now' tag e).Cost W (a + 2 * a' + 15 * c) := by
  have go {β} q {k : _ → M.Adv Turned Turned.Ans β} {n} (z : strays 86400 2 w 2 q = 0) (h : ∀ a, (k a).Cost W n) :
      (call (RG := Turned.Ans) q >>= k).Cost W (c + n) := ((Comp.Cost.ask (w := W) (.inr q)).mono (hc q z)).bind h
  have nx {β} j i {k : _ → M.Adv Turned Turned.Ans (Option β)} {n} (z : outside 86400 2 w 2 (.step j i) = 0)
      (h : ∀ a, (k a).Cost W n) : (next j i k).Cost W (c + n) := go _ z fun a => by
    rcases Option.bind a strings with _ | a
    exacts [.pure .., h a]
  have gr {β} ok {k : M.Adv Turned Turned.Ans (Option β)} {n} (h : k.Cost W n) : (granted ok k).Cost W n := by
    cases ok
    exacts [.pure .., h]
  have se {β} pk k j (hj : j < 2) {f : _ → M.Adv Turned Turned.Ans (Option β)} {n} (h : ∀ a, (f a).Cost W n) :
      (session pk tag (ans k) e j f).Cost W (c + (c + (c + (a' + (c + n))))) :=
    nx _ _ (by simp [outside, hj]) fun _ => nx _ _ (by simp [outside, hj]) fun _ => nx _ _ (by simp [outside, hj]) fun _ =>
      (ha ..).bind fun _ => nx _ _ (by simp [outside, hj]) fun _ => h _
  refine (hm.bind (m := c + (c + (c + (c + (c + (c + (c + (c + (a' + (c + (c + (c + (c + (c + (a' + (c + (c + 0))))))))))))))))) ?_).mono (by omega)
  rintro (_ | ⟨k, pk, r⟩); · exact .pure ..
  iterate 3 refine go _ rfl fun _ => gr _ ?_
  refine go _ rfl fun _ => nx _ _ l fun _ => se _ _ _ two_pos fun _ => nx _ _ u fun _ => se _ _ _ one_lt_two fun _ => go _ rfl fun _ => .pure ..

/-- The counts hold for a run of up to 24 hours that begins at any time, followed by a guess that may hash. -/
theorem whole_fits {M : Model Final.Bytes (Sylvanite.Bridge.RB Final.Bytes Block)} {K} {mk : Comp _ _ (Option (K × _))} {ans a a' a'' n}
    (hm : mk.QBound a) (ha : ∀ k r, (ans k r).QBound a') (h : a + 2 * a' + a'' ≤ 2 ^ n) (x x' tag e) {now now' : U64} (l : now ≤ now')
    (u : now'.val ≤ now.val + 86400) {guess : _ → Comp _ _ Bool} (hg : ∀ o, (guess o).QBound a'') :
    let A : M.Adv Turned Turned.Ans Bool := whole mk ans x x' now now' tag e >>= fun o => alone (hon (guess o))
    Within A (fun _ => []) callsT (counts n) ∧ Model.Calls A (strays 86400 2 (now.val / 86400) 2) 0 := by
  intro A
  replace u : outside 86400 2 (now.val / 86400) 2 (.step 0 (.clock now')) = 0 := if_pos (by have : now.val ≤ now'.val := l; omega)
  replace l : outside 86400 2 (now.val / 86400) 2 (.step 0 (.clock now)) = 0 := if_pos (by omega)
  have c (w : Turned → ℕ) k (h : ∀ q, strays 86400 2 (now.val / 86400) 2 q = 0 → w q ≤ k) {n} (z : 15 * k ≤ n) : Model.Calls A w n :=
    ((cost_whole (c := k) (Calls.alone ..) (fun _ _ => Calls.alone ..) h l u).bind fun _ => Calls.alone ..).mono (by omega)
  have o (f : Cli Unit → ℕ) (h : ∀ x, f x ≤ 1) : Model.Calls A (fun q => ((callsT q).map f).sum) (2 ^ 20) := c _ 1 (fun q _ => by
    refine (List.sum_le_card_nsmul _ 1 (by simpa using fun x _ => h x)).trans ?_
    cases q <;> simp [callsT, calls_once]) (by norm_num)
  have z k : Model.Calls A (fun _ => 0) k := (Calls.zero _).mono (Nat.zero_le _)
  exact ⟨⟨((cost_whole (c := 0) (hashes_alone hm) (fun _ _ => hashes_alone (ha ..)) (fun _ _ => le_rfl) l u).bind
    fun _ => hashes_alone (hg _)).mono h,
    z _, z _, z _, z _, z _, z _, z _, o _ (by rintro (_ | _ | _) <;> simp [Cli.wLoad]), o _ (by rintro (_ | _ | _) <;> simp [Cli.wStart]),
    o _ (by rintro (_ | _ | _) <;> simp [Cli.wFinish])⟩, c _ 0 (fun _ => le_of_eq) le_rfl⟩

/-! ### The run ends -/
section
open Server Final.Scheme
open Sylvanite.Comp (pure_def pure_bind')
variable {Leak β : Type} (S : Scheme Q R Leak) (sh : sylvanite_core.scheme.Shape) (short : Bytes → Comp Q R (Option Bytes)) (bit : Bool)

/-- A game that only hashes, and returns `false` under `H` with probability at most `ε H`. -/
def Fails (P : M.Prog Bool) (ε : (∀ q, R q) → ℝ≥0∞) : Prop := ∃ c, P = hon c ∧ ∀ H, c.eval H false ≤ ε H

theorem Fails.mono {P : M.Prog Bool} {ε ε'} (h : Fails P ε) (l : ∀ H, ε H ≤ ε' H) : Fails P ε' :=
  h.imp fun _ h => ⟨h.1, fun H => (h.2 H).trans (l H)⟩
theorem Fails.lost {ε : (∀ q, R q) → ℝ≥0∞} : Fails (M := M) (pure false) fun H => (pure false : Comp Q R Bool).eval H false + ε H :=
  ⟨pure false, rfl, fun _ => le_self_add⟩
theorem Fails.glue {p : Comp Q R β} {k : β → M.Prog Bool} {ε : β → _} {ε'} (h : ∀ a, Fails (k a) (ε a))
    (l : ∀ H (c : β → Comp Q R Bool), (∀ a, (c a).eval H false ≤ ε a H) → (p >>= c).eval H false ≤ ε' H) : Fails (hon p >>= k) ε' := by
  choose c e h using h
  exact ⟨p >>= c, by rw [hon_bind, funext e], fun H => l H c fun a => h a H⟩
theorem Fails.step {p : Comp Q R β} {k : β → M.Prog Bool} {q : β → Comp Q R Bool} {ε : (∀ q, R q) → ℝ≥0∞}
    (h : ∀ a, Fails (k a) fun H => (q a).eval H false + ε H) : Fails (hon p >>= k) fun H => (p >>= q).eval H false + ε H :=
  .glue h fun _ _ => step_le
theorem Fails.skip {p : Comp Q R β} {k : β → M.Prog Bool} {ε} (h : ∀ a, Fails (k a) ε) : Fails (hon p >>= k) ε :=
  .glue h fun _ _ => skip_le

/-- The game from given states of the challenger, the clients and the OPRF. -/
noncomputable def resume (f : α → Bool) (A : M.Adv Turned Turned.Ans α) (w : Option Window) (s : Mid g) (c : S.Clients) : M.Prog Bool :=
  (f ·.1.1.1) <$> Model.serve (S.clients ⊤) (wrap (mid g true sh short) (wrap (turned g bit) A w) s) c

variable {g S sh short bit} {f : α → Bool} {w : Option Window} {s : Mid g} {c : S.Clients}

theorem resume_hon {p : Comp Q R β} {k : β → M.Adv Turned Turned.Ans α} :
    resume g S sh short bit f (alone (hon p) >>= k) w s c = hon p >>= fun a => resume g S sh short bit f (k a) w s c := by
  simp only [resume, wrap_bind, wrap_alone, wrap_map, serve_bind, serve_map, serve_alone, bind_map_left, map_bind]

theorem resume_call {q} {k : _ → M.Adv Turned Turned.Ans α} : resume g S sh short bit f (call q >>= k) w s c =
    Model.serve (S.clients ⊤) (wrap (mid g true sh short) (turned g bit q w) s) c >>= fun o =>
      resume g S sh short bit f (k o.1.1.1) o.1.1.2 o.1.2 o.2 := by
  simp only [resume, wrap_bind, Model.wrap_call, serve_bind, map_bind]

/-- The window of the exchange, and the client that the name `n` reaches. -/
def Hidden (w : Window) : Prop := w.n = 0 ∧ w.n' = 1 ∧ w.v = 0 ∧ w.jobs = [0]
def other (bit : Bool) (n : ℕ) : ℕ := if bit then Equiv.swap 0 1 n else n

theorem resume_next {f : Option α → Bool} {w} (hw : Hidden w) {n} (hn : n = 0 ∨ n = 1) {i} {k : _ → M.Adv Turned Turned.Ans (Option α)}
    (hi : i = .open 0 ∨ ∃ c e, i = .on 0 c e ∧ ∀ j ∈ jobs c, j = 0) :
    resume g S sh short bit f (next n i k) (some w) s c = Model.serve (S.clients ⊤) (mid g true sh short (.step (other bit n) i) s) c >>= fun o =>
      (strings o.1.1).elim (pure (f none)) fun y => resume g S sh short bit f (k y) (some w) o.1.2 o.2 := by
  refine resume_call.trans ?_
  have : turned (M := M) g bit (.wire (.step n i)) (some w) = (some ·, some w) <$> call (RG := Wire.Ans) (.step (other bit n) i) := by
    obtain ⟨_, _, _, _, _, _⟩ := w
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    obtain rfl | ⟨c, e, rfl, h⟩ := hi
    · simp [turned, Window.has, hn, other]
    · simp only [turned, Window.has, hn, other, not_true, if_false, if_true]
      rw [if_pos (by simpa using h)]
  rw [this, wrap_map, Model.wrap_call, serve_map, bind_map_left]
  congr 1; funext o
  dsimp only [Option.bind_some]
  cases strings o.1.1 <;> rfl

theorem mid_open {d : ℕ → Ideal g} {r no σ out key loads m} (h : (d m).link 0 = none) :
    mid (M := M) (Leak := Leak) g true sh short (.step m (.open 0)) ⟨(d, (some r, no), σ), out, key, loads⟩ = pure (done,
      ⟨(update d m { d m with link := update (d m).link 0 (some (some ⟨no, r, (d m).period, 0⟩)) }, (some r, no + 1), σ), out, key, loads⟩) := by
  simp only [mid, Ideal.world, h]; rfl

theorem mid_on {d : ℕ → Ideal g} {z σ out key loads m k x e D} (hD : d m = D) (h : D.link 0 = some (some k)) (n : ¬ Barred D.job 0 x) :
    mid (M := M) (Leak := Leak) g true sh short (.step m (.on 0 x e)) ⟨(d, z, σ), out, key, loads⟩ =
      (fun o => (o.1.1, ⟨(update d m (D.act 0 k e o.1.2.1.1 o.1.2.1.2 x), z,
          { σ with seat := update σ.seat k.no o.1.2.2.1, starts := o.1.2.2.2 }), update out m (update (out m) (jobOf x) o.2.2),
        if (σ.seat k.no).loaded then key else update key k.no loads, o.2.1⟩)) <$>
      wrap (turn (key k.no) ((D.inputs (jobOf x)).getD [])) (serve g sh short x e (D.see k x) (σ.seat k.no) σ.starts)
        (loads, out m (jobOf x)) := by
  subst hD
  simp only [mid, Ideal.world, h, Option.join_some, if_neg n, keeper, Option.map_some, Option.getD_some]
  erw [wrap_map, wrap_map, Functor.map_map, Functor.map_map]
  cases x <;> rfl

theorem mid_vouch {d : ℕ → Ideal g} {z σ out key loads pk r} :
    mid (M := M) (Leak := Leak) g true sh short (.ask (.vouch pk r)) ⟨(d, z, σ), out, key, loads⟩ = (fun o => (decide (o.2 = some (b r)),
      ⟨(d, z, { σ with shared := (vouched r σ.shared (o.2 = some (b r))).2 }), out, key, loads + 1⟩)) <$>
      call (RG := Cli.Ans Leak) (.load (.full (b pk) (b r))) := by
  simp only [mid, Ideal.world, keeper]
  erw [wrap_map, wrap_map, Model.wrap_call, turn, Functor.map_map, Functor.map_map, Functor.map_map]

theorem mid_publish {d : ℕ → Ideal g} {z σ out key loads l} (h : ∀ r ∈ l.val, b r ∈ σ.shared.valid) :
    mid (M := M) (Leak := Leak) g true sh short (.ask (.publish l)) ⟨(d, z, σ), out, key, loads⟩ = pure (true,
      ⟨(d, (l.val.head?.map b, z.2), { σ with shared := { σ.shared with list := l } }), out, key, loads⟩) := by
  simp only [mid, Ideal.world, keeper, publish, if_pos fun _ => h]
  rfl

theorem mid_peek {m} : mid (M := M) (Leak := Leak) g true sh short (.peek m) s = pure ((s.w.1 m).peek, s) := rfl

theorem mid_tell {d : ℕ → Ideal g} {z σ out key loads m j x} (h : (d m).inputs j.val = none) :
    mid (M := M) (Leak := Leak) g true sh short (.tell m j x) ⟨(d, z, σ), out, key, loads⟩ = pure ((),
      ⟨(update d m { d m with inputs := update (d m).inputs j.val (some (x.val.map b)) }, z, σ), out, key, loads⟩) := by
  simp only [mid, Ideal.world, h]; rfl

theorem mid_collect {m j r t} (h : (s.w.1 m).job j.val = .got r t ()) :
    mid (M := M) (Leak := Leak) g true sh short (.step m (.collect j)) s = pure ((0, some (.ok (s.out m j.val))), { s with
      w := (update s.w.1 m { s.w.1 m with job := update (s.w.1 m).job j.val .over }, s.w.2) }) := by
  simp only [mid, h]; rfl

theorem resume_both {β r t} {z : β} {n w} (hw : Hidden w) (h : ∀ m, m = 0 ∨ m = 1 → (s.w.1 m).job 0 = .got r t ()) :
    resume (M := M) g S sh short bit (ended n) (call (RG := Turned.Ans) (.both 0#u64) >>= fun y =>
      pure (y.bind fun y => (strings y.1).bind fun u => (strings y.2).map ((z, u, ·)))) (some w) s c =
      pure (decide ((s.out 0 0).length = n ∧ (s.out 1 0).length = n)) := by
  obtain ⟨_, _, _, _, _, _⟩ := w
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
  rw [resume_call]
  simp only [turned, wrap_bind, Model.wrap_call, mid_peek, pure_bind]
  rw [if_pos ⟨by simp, r, t, h 0 (.inl rfl), h 1 (.inr rfl)⟩, wrap_bind, Model.wrap_call, mid_collect (h 0 (.inl rfl)), pure_bind, wrap_map,
    Model.wrap_call, mid_collect (r := r) (t := t) (by simpa using h 1 (.inr rfl))]
  rfl

abbrev sound : Host := ⟨true, true, ⟨true, true⟩, ⟨true, true⟩⟩

/-- Client `m` can begin a session. -/
structure Ready (s : Mid g) (c : S.Clients) (m : ℕ) (r : Bytes) (xs : List Bytes) : Prop where
  link : (s.w.1 m).link 0 = none
  ref : s.w.2.1.1 = some r
  seat : ∀ j, s.w.2.1.2 ≤ j → s.w.2.2.seat j = {}
  inputs : (s.w.1 m).inputs 0 = some xs
  job : (s.w.1 m).job 0 = .fresh
  count : (s.w.1 m).count = 0
  keys : c.keys.length = s.loads
  starts : c.sessions.length = s.w.2.2.starts

theorem session_ends {code trusted} {s : Mid (usual code trusted)} {f : Option α → Bool} (hf : f none = false) {w} (hw : Hidden w) {n} (hn : n = 0 ∨ n = 1)
    {pk tag : V} {ans r xs} {k : _ → M.Adv Turned Turned.Ans (Option α)} {ε : (∀ q, R q) → ℝ≥0∞} (a : Ready s c (other bit n) r xs) (fit : Fits sh (xs.map List.length) tag)
    (h : ∀ req (s' : Mid (usual code trusted)) c', (∀ m xs, m ≠ other bit n → Ready s c m r xs → Ready s' c' m r xs) →
      (∀ m, m ≠ other bit n → s'.w.1 m = s.w.1 m ∧ s'.out m = s.out m) → (s'.w.1 (other bit n)).job 0 = .got r (b tag) () →
      Fails (resume _ S sh short bit f (k req) (some w) s' c') fun H =>
        (pure (decide ((s'.out (other bit n) 0).length = xs.length)) : Comp Q R Bool).eval H false + ε H) :
    Fails (resume _ S sh short bit f (session pk tag ans sound n k) (some w) s c) fun H =>
      (Server.loads S (b pk) r (Server.blinds S (fun q => Final.cut <$> ans q) (b tag) xs)).eval H false + ε H := by
  obtain ⟨⟨d, ⟨z, no⟩, σ⟩, out, key, loads⟩ := s
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := a
  dsimp only at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  subst a₂
  generalize em : other bit n = m at *
  rw [session, resume_next hw hn (.inl rfl), em, mid_open a₁]
  change Fails (resume _ S sh short bit f _ _ _ c) _
  rw [resume_next hw hn (.inr ⟨_, _, rfl, by simp [jobs]⟩), em, mid_on (k := ⟨no, r, (d m).period, 0⟩) (update_self ..) (by simp) (by simp [Barred])]
  simp only [serve, Ideal.see, a₃ no le_rfl, Holder.simKey, turn, wrap_bind, wrap_map, Model.wrap_call, serve_bind, serve_map, serve_call, Scheme.clients,
    bind_map_left, bind_assoc, map_bind, hon_bind, hon_pure, pure_def, pure_bind', Bool.false_eq_true, if_false]
  refine Fails.step ?_
  rintro ⟨l, _ | ck⟩
  · simpa [hf, strings] using Fails.lost
  by_cases e : S.cref ck = r; swap
  · simpa [hf, strings, e, Option.filter_some] using Fails.lost
  simp only [Option.map_some, e, if_true, Option.filter_some, decide_true, Option.elim_some, wrap_map, wrap_alone, serve_map, serve_alone, bind_map_left,
    Functor.map_map, strings, update_self, update_idem, Ideal.act]
  refine Fails.skip fun _ => ?_
  rw [resume_next hw hn (.inr ⟨_, _, rfl, by simp [jobs]⟩), em, mid_on (k := ⟨no, r, (d m).period, 0⟩) (update_self ..) (by simp) (by simp [Barred, a₅])]
  have v₀ : (0#u64).val = 0 := rfl
  have v₂ : ¬ (2#u64).val ≤ 0 := by decide
  have v₈ : ((0 : Fin ((8#u64).val + 1)) : ℕ) < (8#u64).val := by decide
  simp only [serve, Ideal.see, Holder.simJob, turn, wrap_bind, wrap_map, Model.wrap_call, serve_bind, serve_map, serve_call, Scheme.clients,
    bind_map_left, bind_assoc, map_bind, hon_bind, hon_pure, pure_def, pure_bind', Bool.false_eq_true, if_false, update_self, update_idem, a₄, a₆, jobOf,
    Option.getD_some, fit, not_true, lt_self_iff_false, decide_false, Bool.not_true, Holder.Phase.isSent, Bool.or_self, if_true, v₀, v₂, v₈, decide_true,
    Set.setOf_false, Set.ncard_empty, Nat.reduceLeDiff, or_self, ← a₇, List.getElem?_concat_length]
  refine Fails.step ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩
  · simpa [hf, strings] using Fails.lost
  simp only [Option.map_some, Option.elim_some, strings, Option.isSome_some, if_true, Ideal.act, v₀, a₅, lt_self_iff_false, decide_false, Bool.and_false,
    Bool.false_eq_true, if_false, List.flatten_cons, List.flatten_nil, List.append_nil, bind_map_left]
  rw [resume_hon]
  refine Fails.step fun p => ?_
  rw [resume_next hw hn (.inr ⟨_, _, rfl, by simp [jobs]⟩), em, mid_on (k := ⟨no, r, (d m).period, 0⟩) (update_self ..) (by simp) (by simp [Barred])]
  simp only [serve, Ideal.see, Holder.simJob, turn, wrap_bind, wrap_map, Model.wrap_call, serve_bind, serve_map, serve_call, Scheme.clients,
    bind_map_left, bind_assoc, map_bind, hon_bind, hon_pure, pure_def, pure_bind', Bool.false_eq_true, if_false, update_self, update_idem, a₄, a₆, jobOf,
    lt_self_iff_false, decide_false, Bool.not_true, Holder.Phase.isSent, if_true, v₀, v₂, v₈, decide_true,
    or_self, ← a₈, List.getElem?_concat_length, top_le_iff, ENat.natCast_ne_top, b_vec, Server.closes, map_eq_pure_bind]
  refine Fails.step ?_
  rintro ⟨⟨l, _ | y⟩, st⟩
  · simpa [hf, strings] using Fails.lost
  simp only [Option.map_some, Option.isSome_some, Option.elim_some, if_true, Option.getD_some, Model.wrap_pure, serve_pure, pure_bind', strings]
  refine (h (req, p) _ _ (fun j ys n a => ⟨?_, rfl, fun i l => ?_, ?_, ?_, ?_, by simp, by simp⟩) (fun j n => ⟨update_of_ne n .., update_of_ne n ..⟩) ?_).mono
    fun H => by simp
  · simpa [n] using a.link
  · exact (update_of_ne (by dsimp only at l; omega) ..).trans (a₃ i (by dsimp only at l; omega))
  · simpa [n] using a.inputs
  · simpa [n] using a.job
  · simpa [n] using a.count
  · have u (x) : update d m x m = x := update_self ..
    refine (congrArg (fun x : Ideal (usual code trusted) => x.job 0) (u _)).trans ?_
    unfold Ideal.act
    dsimp only
    split
    · rename_i z _
      cases (update_self ..).symm.trans z
      simp [v₀]
    · rename_i z
      exact (z _ _ _ (update_self ..) (by simp)).elim

theorem resume_clock {f : Option α → Bool} {w} (hw : Hidden w) {t} {k : _ → M.Adv Turned Turned.Ans (Option α)} {ε}
    (h : ∀ w' (s' : Mid g), Hidden w' → (∀ m r xs, Ready s c m r xs → Ready s' c m r xs) → (∀ m, (s'.w.1 m).job = (s.w.1 m).job) → s'.out = s.out →
      Fails (resume g S sh short bit f (k []) (some w') s' c) ε) : Fails (resume g S sh short bit f (next 0 (.clock t) k) (some w) s c) ε := by
  have tick m (s : Mid g) : ∃ s' : Mid g, mid (M := M) (Leak := Leak) g true sh short (.step m (.clock t)) s = pure (done, s') ∧
      (∀ m r xs, Ready s c m r xs → Ready s' c m r xs) ∧ (∀ m, (s'.w.1 m).job = (s.w.1 m).job) ∧ s'.out = s.out := by
    obtain ⟨⟨d, z, σ⟩, out, key, loads⟩ := s
    refine ⟨_, rfl, fun j r xs a => ?_, fun j => ?_, rfl⟩ <;> dsimp only <;> split
    · exact a
    · by_cases e : j = m
      · subst e; exact ⟨by simpa using a.link, a.ref, a.seat, by simpa using a.inputs, by simpa using a.job, by simp, a.keys, a.starts⟩
      · exact ⟨by simpa [e] using a.link, a.ref, a.seat, by simpa [e] using a.inputs, by simpa [e] using a.job, by simpa [e] using a.count, a.keys, a.starts⟩
    · rfl
    · by_cases e : j = m <;> simp [e]
  obtain ⟨s₁, e₁, a₁, b₁, c₁⟩ := tick w.n s
  obtain ⟨s₂, e₂, a₂, b₂, c₂⟩ := tick w.n' s₁
  rw [next, resume_call]
  simp only [turned, Window.has, hw.1, true_or, not_true, if_false, wrap_bind, wrap_map, Model.wrap_call]
  rw [← hw.1, e₁, pure_bind, e₂]
  refine h _ s₂ ?_ (fun m r xs a => a₂ _ _ _ (a₁ _ _ _ a)) (fun m => (b₂ m).trans (b₁ m)) (c₂.trans c₁)
  split <;> exact hw

theorem sessions_end {code trusted} {s : Mid (usual code trusted)} {w} (hw : Hidden w) {pk tag : V} {ans r y y' n now} {z : β}
    (r₀ : Ready s c (other bit 0) r y) (r₁ : Ready s c (other bit 1) r y') (l : y.length = n) (l' : y'.length = n)
    (f : Fits sh (y.map List.length) tag) (f' : Fits sh (y'.map List.length) tag) :
    let one x H := (Server.loads S (b pk) r (Server.blinds S (fun q => Final.cut <$> ans q) (b tag) x)).eval H false
    Fails (resume (M := M) _ S sh short bit (ended n) (session pk tag ans sound 0 fun req => next 0 (.clock now) fun _ =>
      session pk tag ans sound 1 fun req' => call (RG := Turned.Ans) (.both 0#u64) >>= fun y =>
        pure (y.bind fun y => (strings y.1).bind fun u => (strings y.2).map (((z, req, req'), u, ·)))) (some w) s c) fun H => one y H + one y' H := by
  have ne : other bit 1 ≠ other bit 0 := by cases bit <;> decide
  refine session_ends rfl hw (.inl rfl) r₀ f fun req s₁ c₁ rd _ got => resume_clock hw fun w s₂ hw rd' j u =>
    (session_ends rfl hw (.inr rfl) (rd' _ _ _ (rd _ _ ne r₁)) f' fun req' s₃ c₃ _ same got' => ?_).mono fun H => (add_comm ..).le
  have ⟨e₁, e₂⟩ := same _ ne.symm
  rw [← j, ← e₁] at got
  rw [resume_both hw (r := r) (t := b tag) (by cases bit <;> rintro _ (rfl | rfl) <;> assumption), l, l', ← u, ← e₂]
  refine ⟨pure _, rfl, fun H => ?_⟩
  have : other true 0 = 1 ∧ other true 1 = 0 ∧ other false 0 = 0 ∧ other false 1 = 1 := by decide
  by_cases p : (s₃.out 0 0).length = n <;> by_cases q : (s₃.out 1 0).length = n <;> cases bit <;> simp [p, q, this]

theorem whole_fails {K code trusted} (mk : Comp Q R (Option (K × Bytes × Bytes))) (ans) {x x' : alloc.vec.Vec V} (now now') {tag : V} {n}
    (fit : Fits sh ((x.val.map b).map List.length) tag) (e : x.val.map (·.length) = x'.val.map (·.length)) (hn : x.length = n) :
    let one x H := (Server.session S ((·.map fun k => (k.1, Final.cut k.2.1, Final.cut k.2.2)) <$> mk) (fun k q => Final.cut <$> ans k q)
      (b tag) (x.val.map b)).eval H false
    Fails (resume (M := M) (usual code trusted) S sh short bit (ended n) (whole mk ans x x' now now' tag sound) none {} {}) fun H =>
      one x H + one x' H + one x H := by
  intro one
  rw [whole, resume_hon]
  simp only [one, Server.session, bind_map_left]
  refine Fails.glue (ε := fun o H => _ + _ + _) ?_ fun _ _ => bind_le
  rintro (_ | ⟨k, pk, r⟩)
  · exact Fails.lost.mono fun H => (add_assoc ..).ge
  simp only [Option.map_some, Option.elim_some]
  rw [resume_call]
  simp only [turned, wrap_map, Model.wrap_call]
  rw [mid_vouch]
  simp only [serve_map, serve_call, Scheme.clients, bind_map_left, hon_bind, bind_assoc, hon_pure, pure_def, pure_bind', b_vec, Option.getD_some]
  refine (Fails.step (q := _) (ε := fun H => _ + _) ?_).mono fun H => (add_comm ..).le
  rintro ⟨l, _ | ck⟩
  · exact Fails.lost
  by_cases a : S.cref ck = Final.cut r; swap
  · simp only [Option.map_some, Option.some.injEq, a, granted, Option.filter_some, decide_false, Bool.false_eq_true, if_false]
    exact Fails.lost
  refine Fails.mono ?_ fun H => le_add_self
  simp only [Option.map_some, a, decide_true, granted, if_true, vouched]
  rw [resume_call]
  simp only [turned, wrap_map, Model.wrap_call]
  rw [mid_publish (by simp)]
  change Fails (resume _ S sh short bit _ (call _ >>= _) none _ _) _
  rw [resume_call]
  simp only [turned, wrap_bind, Model.wrap_call, mid_peek, pure_bind]
  rw [if_pos ⟨by simp, by simp [Level, Ideal.peek]⟩]
  change Fails (resume _ S sh short bit _ (call _ >>= _) _ _ _) _
  rw [resume_call]
  simp only [turned]
  rw [if_pos ⟨e, by simp⟩, wrap_bind, Model.wrap_call, mid_tell rfl, pure_bind, wrap_map, Model.wrap_call, mid_tell (by simp)]
  change Fails (resume _ S sh short bit _ (next ..) _ _ _) _
  have lens : (x.val.map b).map List.length = (x'.val.map b).map List.length := by simpa [b, bytesV, Function.comp_def] using e
  have hn' : x'.length = n := by simpa [← hn] using (congrArg List.length e).symm
  refine resume_clock ⟨rfl, rfl, rfl, rfl⟩ fun w s hw rd _ _ => ?_
  have r₀ := rd 0 (Final.cut r) (x.val.map b) ⟨by simp, by simp [b_vec], fun _ _ => rfl, by simp, by simp, by simp, rfl, rfl⟩
  have r₁ := rd 1 (Final.cut r) (x'.val.map b) ⟨by simp, by simp [b_vec], fun _ _ => rfl, by simp, by simp, by simp, rfl, rfl⟩
  simp only [← b_vec pk] at r₀ r₁ ⊢
  cases bit
  · exact sessions_end hw r₀ r₁ (by simpa using hn) (by simpa using hn') fit (lens ▸ fit)
  · exact (sessions_end (bit := true) hw r₁ r₀ (by simpa using hn') (by simpa using hn) (lens ▸ fit) fit).mono fun H => (add_comm ..).le
end

/-! ### The run with the server of the suite -/
section
variable (s : SuiteId) (v : s.verifiable = true) (trusted : Bool) {x x' : alloc.vec.Vec V} {tag : V} (now now' : U64)

/-- The run with the honest server of the suite, on a host without faults. -/
noncomputable abbrev served {M : Model Final.Bytes (Sylvanite.Bridge.RB Final.Bytes Block)} (x x' tag) :=
  whole (M := M) (Server.keys s) (Server.answers s (b tag)) x x' now now' tag sound

/-- The run, then a guess that may hash. -/
noncomputable abbrev judged {M : Model Final.Bytes (Sylvanite.Bridge.RB Final.Bytes Block)} (x x' : alloc.vec.Vec V) (tag : V)
    (guess : Option (((s.D.lazySpec.SK × Bytes) × (Bytes × Bytes) × Bytes × Bytes) × List Bytes × List Bytes) →
      Comp Final.Bytes (Sylvanite.Bridge.RB Final.Bytes Block) Bool) : M.Adv Turned Turned.Ans Bool :=
  served s now now' x x' tag >>= fun o => alone (hon (guess o))

theorem fits {sh} (e : sylvanite_core.scheme.shape s.rust.id = .ok (some sh)) (hx : Allowed s.P.nMain s.tagged (b tag) (x.val.map b)) :
    Fits sh ((x.val.map b).map List.length) tag := by
  obtain ⟨z, hz, sp⟩ := Impl.Scheme.naming.shape s.rust.id s.shippedPoints.known
  obtain ⟨_, es, _, rfl, o, t, -⟩ := WP.spec_imp_exists sp
  cases Result.ok_injective (e.symm.trans es)
  have : sylvanite_core.suites.suite s.rust.id = .ok (some s.rust) := by
    cases s
    exacts [(congrArg _ (show _ = 2#u8 by decide +kernel)).trans rfl, (congrArg _ (show _ = 3#u8 by decide +kernel)).trans rfl,
      (congrArg _ (show _ = 4#u8 by decide +kernel)).trans rfl, (congrArg _ (show _ = 5#u8 by decide +kernel)).trans rfl]
  cases Result.ok_injective (hz.symm.trans this)
  have : s.rust.n_main.val = s.P.nMain ∧ (s.rust.tau.val = 2 ↔ s.tagged) := by cases s <;> decide +kernel
  have l : (b tag).length = tag.length := by simp [b, bytesV]
  refine ⟨by simpa [o, this.1] using hx.2.2.1, ?_, l ▸ hx.1, by simpa using hx.2.2.2⟩
  cases h : s.tagged
  · exact .inr (by rw [← l, hx.2.1 h]; rfl)
  · exact .inl (t.2 (this.2.2 h))

/-- Two different lists of inputs with equal lengths are allowed in every suite. -/
theorem inputs : ∃ x x' : alloc.vec.Vec V, x ≠ x' ∧ x.val.map (·.length) = x'.val.map (·.length) ∧
    Allowed s.P.nMain s.tagged (b (vec [])) (x.val.map b) ∧ Allowed s.P.nMain s.tagged (b (vec [])) (x'.val.map b) := by
  have l : s.P.nMain ≤ 31 ∧ 0 < s.P.nMain := by cases s <;> decide
  have a y : Allowed s.P.nMain s.tagged (b (vec [])) ((List.replicate s.P.nMain (vec [y])).map b) :=
    ⟨by simp [b_vec, Final.cut], fun _ => by simp [b_vec, Final.cut], by simp, by simp [b_vec, Final.cut]⟩
  refine ⟨.from (.replicate s.P.nMain (vec [0])) (by scalar_tac), .from (.replicate s.P.nMain (vec [1])) (by scalar_tac), fun e => ?_,
    by simp [vec, Final.cut], by simpa using a 0, by simpa using a 1⟩
  have := congrArg (·.val.map b) e
  simp [b_vec, Final.cut, l.2.ne'] at this

include v in
/-- The strings of the server pass through `vec` unchanged, or as validation reads them. -/
theorem cut_le (t y O) : (Server.session (s.D.spec.mapLeak noAttempt) ((·.map fun k => (k.1, Final.cut k.2.1, Final.cut k.2.2)) <$> Server.keys s)
      (fun k q => Final.cut <$> Server.answers s t k q) t y).eval O = (Server.session s.D.spec (Server.keys s) (Server.answers s t) t y).eval O := by
  refine (Server.session_same (S := s.D.spec) (S' := s.D.spec.mapLeak noAttempt) id id (fun _ => rfl) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ => by simp) ..).trans ((Server.session_congr _ (ans' := Server.answers s t) rfl (fun k q => ?_) ..).trans ?_)
  · rw [Comp.eval_map]
    refine (bind_congr_support _ fun p z => ?_).trans (PMF.bind_pure _)
    obtain ⟨⟨l, o⟩, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((Comp.eval_map ..) ▸ z)
    refine congrArg _ (if_pos ?_)
    cases o; · simp
    rw [show (s.D.lazySpec.blindEval k t q).eval O = (s.D.spec.blindEval k t q).eval O from
      ((s.clientLaws.reads' O).blindEval ..).trans ((s.clientLaws.reads O).blindEval ..).symm] at m
    exact ((s.tokFits v).response O _ _ _ _ _ m).trans_lt (by cases s <;> first | exact absurd v (by decide) | decide +kernel)
  · simp only [Server.session, Server.keys, Server.make, bind_map_left, bind_assoc]
    congr 2; funext z; congr 1; funext ⟨l, o⟩
    rcases o with _ | ⟨k, pk⟩; · rfl
    have r : Final.cut (s.D.lazySpec.ref k) = s.D.lazySpec.ref k := if_pos ((Setting.len_kref ..).trans_lt (by decide))
    have c : Final.cut (Final.cut pk) = Final.cut pk := by unfold Final.cut; split <;> simp [*]
    have a z : s.D.spec.validate (Final.cut pk) z = s.D.spec.validate pk z :=
      congrArg (fun x => (expect z <$> liftR ((0, ·) <$> (s.C.seeding _).wValidate s.D.W x)).subst s.D.β.lower) c
    simp only [Option.map_some, Option.elim_some, r, Server.loads, a]

variable (hx : Allowed s.P.nMain s.tagged (b tag) (x.val.map b)) (hx' : Allowed s.P.nMain s.tagged (b tag) (x'.val.map b))
  (e : x.val.map (·.length) = x'.val.map (·.length))
include v hx hx' e

theorem served_runs {M : Model Final.Bytes (Sylvanite.Bridge.RB Final.Bytes Block)} (r : Server.Random M) (Y : M.Slices) (h : ∀ O, Hashing O) (bit) :
    let g := usual s.rust.id trusted
    1 - 1 / 2 ^ 76 ≤ game (sliced Y) (fun O => letI := h O; Impl.Scheme.plain) g true
      (exchanged g bit (ended s.P.nMain <$> served s now now' x x' tag)) := by
  intro g
  obtain ⟨sh, es, -⟩ := shaped s.shippedPoints.known
  obtain ⟨c, ec, l⟩ := whole_fails (M := M) (S := s.D.spec.mapLeak noAttempt) (short := s.D.lazySpec.shorten) (bit := bit) (code := s.rust.id)
    (trusted := trusted) (Server.keys s) (Server.answers s (b tag)) now now' (fits s es hx) e (n := s.P.nMain) (by simpa using hx.2.2.1)
  refine le_of_le_of_eq (Server.small s r (S := s.D.spec) (fun _ _ => rfl) hx hx' fun O => (l O).trans_eq ?_)
    (Eq.symm ((games s.shippedPoints (Z := sliced Y) h Y.fixed rfl ⟨(admitted _ trusted).1, (admitted _ trusted).2.1, (admitted _ trusted).2.2⟩ es ..).trans ((sliced_mean Y ..).trans ?_)))
  · simp only [cut_le s v]
  · rw [← ec]
    simp only [Scheme.withClients, midPlay, exchanged, resume, wrap_map, serve_map, Functor.map_map]
    rfl

variable {now now'} (l : now ≤ now') (u : now'.val ≤ now.val + 86400)
include l u

/-- In a verifiable suite, for trusted and other lists and any span of up to 24 hours: the run with the server of the suite ends in
both worlds, except with probability 2^-76, with the key accepted, the object exchanged and all outputs shown, and no guess from
the key and from what the run shows, with 2^127 hash calls, finds the exchange with advantage above 2^-32. -/
theorem whole_rom (h : ∀ O, Hashing O) {guess : _ → Comp _ _ Bool} (hg : ∀ o, (guess o).QBound (2 ^ 127)) :
    let g := usual s.rust.id trusted
    let real := game (sliced .rom) (fun O => letI := h O; Impl.Scheme.plain) g true
    (∀ bit, 1 - 1 / 2 ^ 76 ≤ real (exchanged g bit (ended s.P.nMain <$> served s now now' x x' tag))) ∧
    gap (real (exchanged g false (judged s now now' x x' tag guess))) (real (exchanged g true (judged s now now' x x' tag guess))) ≤
      1 / 2 ^ 32 :=
  have f := whole_fits (M := Rom) (n := 128) (Server.keys_cost s) (Server.answers_cost s (b tag)) (by norm_num) x x' tag sound l u hg
  ⟨served_runs s v trusted now now' hx hx' e Server.random_rom .rom h, pair_rom s v h trusted _ _ f.1 f.2⟩

/-- The same in the QROM, with 2^63 hash calls. -/
theorem whole_qrom (Y) (h : ∀ O, Hashing O) {guess : _ → Comp _ _ Bool} (hg : ∀ o, (guess o).QBound (2 ^ 63)) :
    let g := usual s.rust.id trusted
    let real := game (M := Qrom Y) (sliced (Slices.rom.extend ..)) (fun O => letI := h O; Impl.Scheme.plain) g true
    (∀ bit, 1 - 1 / 2 ^ 76 ≤ real (exchanged g bit (ended s.P.nMain <$> served s now now' x x' tag))) ∧
    gap (real (exchanged g false (judged s now now' x x' tag guess))) (real (exchanged g true (judged s now now' x x' tag guess))) ≤
      1 / 2 ^ 32 :=
  have f := whole_fits (M := Qrom Y) (n := 64) (Server.keys_cost s) (Server.answers_cost s (b tag)) (by norm_num) x x' tag sound l u hg
  ⟨served_runs s v trusted now now' hx hx' e (Server.random_qrom Y) _ h, pair_qrom s v Y h trusted _ _ f.1 f.2⟩
end

end Sylvanite.Ind.Shipped.Defaults
