import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Plan
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesBox
/-! # The service as a few plain calls, and the hosts that hide keys level by level -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Thin
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Upto serve_bind')
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Many (runOut)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {W : Z → Type}

/-- The pair keys and the hedge of a party. -/
abbrev Ring (G : Setup) := (Party G → Dig) × Dig
/-- Calls of H by the adversary and by others, calls of the oracle, values under a pair key, nonces, seeds, and the first fall of a party. -/
inductive Prim (G : Setup)
  | ora (z : Ora) | side (z : Ora) | ask (x : Point G) | eval (u : Keyed G) | nonce (i : Party G) (s : Source) | seeds (i : Party G) (s : Source) (th : Dig)
  | fall (i : Party G)
abbrev Prim.Ans : Prim G → Type
  | ora z => z.Ans | side z => z.Ans | ask x => x.Ans | eval u => u.Ans | nonce .. => Dig | seeds .. => Fin 64 → Dig | fall _ => Ring G
def Prim.marked : Prim G → Bool | ora _ | ask _ => true | _ => false
def Prim.draws : Prim G → Bool | nonce .. => true | _ => false
abbrev Prims (G : Setup) := Prog (Prim G) Prim.Ans
def asking (x : Point G) : Prims G x.Ans := .ask (.ask x) .ret
def using' (u : Keyed G) : Prims G u.Ans := .ask (.eval u) .ret
def primOf (i : Party G) : (x : Want G) → Prims G x.Ans
  | .ora z => .ask (.side z) .ret
  | .hash x => asking (.hash x.raw)
  | .pub x => asking x
  | .nonce s => .ask (.nonce i s) .ret
  | .seeds s th => .ask (.seeds i s th) .ret
  | .runKey j rid => using' (.run rid (pairOf i j))
  | .tag j th e => using' (.echo i j th e)
  | .check j th e y => (fun v => decide (y = v)) <$> using' (.echo j i th e)
  | .close l v s last m => do
    let give ← (others s i).mapM fun j => using' (.mark l i j v)
    let due ← (others s i).mapM fun j => using' (.mark l j i v)
    let hashes ← if last then ((others s i).zip due).mapM fun x => asking (.markHash v x.1 i x.2) else pure []
    pure (give, hashes, under (← asking (.cover l (total due) v i)) (List.replicate 48 0 ++ m))
  | .due v s sum => (fun l => decide (sum = total l)) <$> (others s i).mapM fun j => using' (.mark .view j i v)
  | .expects v j y => (fun w => decide (y = w)) <$> using' (.mark .view j i v)
/-- What falls have shown. -/
abbrev Rings (G : Setup) := Party G → Option (Ring G)
def thinning : (x : Svc G) → Rings G → Prims G (x.Ans × Rings G)
  | .ora z, F => .ask (.ora z) fun y => .ret (y, F)
  | .side z, F => .ask (.side z) fun y => .ret (y, F)
  | .ask x, F => .ask (.ask x) fun y => .ret (y, F)
  | .fall i, F => (F i).elim (.ask (.fall i) fun k => .ret (k, update F i (some k))) fun k => pure (k, F)
  | .want i x, F => if (F i).isSome then pure (x.junk, F) else (·, F) <$> primOf i x
def thin (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Prim.Ans (G := G)) Bool where
  σ := Rings G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), fun _ => none)
  host x s := alone (thinning x s)
  last b _ := pure b
theorem thin_run (B) : (thin G).run B () = runOut (B ()) thinning fun _ => none := by
  rw [← MoulinMajority.Sealed.aside_alone (thin G).ν (runOut ..), MoulinMajority.Sealed.alone, runOut, Hop.via_bind, Hop.via_serve]; rfl
def shown (K : Vault G) : Rings G := fun i => if i ∈ K.fallen then some (K.ring i) else none
theorem shown_fell {K K' : Vault G} {j} (e : K'.keys = K.keys) (f : K'.fallen = K.fallen ++ [j]) : update (shown K) j (some (K.ring j)) = shown K' := by
  funext i
  by_cases c : i = j
  · subst c; simp [shown, f, Vault.ring, e]
  · simp [shown, f, Vault.ring, e, c]

/-! ## Hosts from routines -/
/-- How a host reads H, a point for a caller, values under pair keys, draws and what they give, and the keys of a party that falls. -/
structure Kit (G : Setup) {Z : Type} (W : Z → Type) where
  ora : (z : Ora) → Prog Z W z.Ans
  meet : Vault G → (x : Point G) → Prog Z W x.Ans
  eval : Keys G → (u : Keyed G) → Prog Z W u.Ans
  (drawn secret nonce : Keys G → Party G → Source → Prog Z W Dig)
  seeds : Keys G → Party G → Source → Dig → Prog Z W (Fin 64 → Dig)
  ring : Keys G → Party G → Prog Z W (Ring G)
variable (c : Kit G W)
def Kit.opened (κ : Keys G) (j : Party G) (s : Source) : Prog Z W (Drawn G) := do pure ⟨j, s, ← c.drawn κ j s, ← c.secret κ j s⟩
def Kit.host : (x : Prim G) → Vault G → Prog Z W (x.Ans × Vault G)
  | .ora z, K | .side z, K => (·, K) <$> c.ora z
  | .ask x, K => (·, K) <$> c.meet K x
  | .eval u, K => (·, K) <$> c.eval K.keys u
  | .nonce i s, K => if i ∈ K.fallen then pure (0, K) else (·, K.noted i (.nonce s)) <$> c.nonce K.keys i s
  | .seeds i s th, K => if i ∈ K.fallen ∨ (i, s) ∉ K.sources then pure (0, K) else (·, K) <$> c.seeds K.keys i s th
  | .fall j, K => if j ∈ K.fallen then pure (0, K) else do
      let k ← c.ring K.keys j
      let l ← (K.sources.filter (·.1 = j)).mapM fun x => c.opened K.keys j x.2
      pure (k, { K with fallen := K.fallen ++ [j], draws := K.draws ++ l })
/-- All routines but meet make calls in P alone. -/
structure Kit.Within (P : Z → Prop) : Prop where
  (ora : ∀ z, Only P (c.ora z)) (eval : ∀ κ u, Only P (c.eval κ u)) (drawn : ∀ κ i s, Only P (c.drawn κ i s)) (secret : ∀ κ i s, Only P (c.secret κ i s))
  (nonce : ∀ κ i s, Only P (c.nonce κ i s)) (seeds : ∀ κ i s th, Only P (c.seeds κ i s th)) (ring : ∀ κ i, Only P (c.ring κ i))
variable {c}
theorem Kit.Within.host {P : Z → Prop} (h : c.Within P) (x : Prim G) (K) (u : ∀ y, x = .ask y → Only P (c.meet K y)) :
    Only P (c.host x K) := by
  cases x with
  | ora z | side z => exact (h.ora z).map _
  | ask x => exact (u x rfl).map _
  | eval u => exact (h.eval ..).map _
  | nonce i s => rw [Kit.host]; split_ifs; exacts [trivial, (h.nonce ..).map _]
  | seeds i s th => rw [Kit.host]; split_ifs; exacts [trivial, (h.seeds ..).map _]
  | fall j =>
    rw [Kit.host]; split_ifs
    · trivial
    have one (s) : Only P (c.opened K.keys j s) := (h.drawn ..).bind fun _ => (h.secret ..).bind fun _ => trivial
    exact (h.ring ..).bind fun _ => (MoulinMajority.Sealed.Only.mapM' (fun _ => one _) _).bind fun _ => trivial
theorem upto_only {o : Z → Bool} {p : Prog Z W α} (h : Only (o · = false) p) : Upto o p 0 := by
  induction p with
  | ret a => exact .ret _
  | draw q k ih => exact ⟨fun b _ => (ih b (h b)).1⟩
  | ask x k ih => exact ⟨by simp [h.1], fun y => by simpa using (ih y (h.2 y)).1⟩
/-- A host over calls that l answers, with a list in its state, and a host over oracles take the same steps. -/
theorem Kit.joint {Z₁ Z₂ Z₃ A : Type} {W₁ : Z₁ → Type} {W₂ : Z₂ → Type} {W₃ : Z₃ → Type} (c : Kit G W₁) (c' : Kit G W₃)
    (l : (y : Z₁) → List A → Prog Z₂ W₂ (W₁ y × List A)) (g : (z : Z₂) → Prog Z W (W₂ z)) (e : (z : Z₃) → Prog Z W (W₃ z))
    (a : Vault G → List A) (w : Keys G → Keys G) (ρ : Party G → List A) (δ : Drawn G → List A)
    (ora : ∀ z s, ((c.ora z).serve l s).via g = (·, s) <$> (c'.ora z).via e)
    (meet : ∀ K x, ((c.meet K x).serve l (a K)).via g = (·, a K) <$> (c'.meet { K with keys := w K.keys } x).via e)
    (eval : ∀ κ u s, ((c.eval κ u).serve l s).via g = (·, s) <$> (c'.eval (w κ) u).via e)
    (nonce : ∀ κ i x s, ((c.nonce κ i x).serve l s).via g = (·, s) <$> (c'.nonce (w κ) i x).via e)
    (seeds : ∀ κ i x th s, ((c.seeds κ i x th).serve l s).via g = (·, s) <$> (c'.seeds (w κ) i x th).via e)
    (ring : ∀ κ j s, ((c.ring κ j).serve l s).via g = (·, s ++ ρ j) <$> (c'.ring (w κ) j).via e)
    (opened : ∀ κ j x s, ((c.opened κ j x).serve l s).via g = (fun z => (z, s ++ δ z)) <$> (c'.opened (w κ) j x).via e)
    (noted : ∀ K x, a { K with sources := x } = a K)
    (fell : ∀ K j d, a { K with fallen := K.fallen ++ [j], draws := K.draws ++ d } = a K ++ ρ j ++ d.flatMap δ) (p : Prims G α) (K : Vault G) :
    (runOut (runOut p c.host K) l (a K)).via g = (runOut p c'.host { K with keys := w K.keys }).via e := by
  refine Many.runOut_joint (b := fun K : Vault G => { K with keys := w K.keys }) (fun x K => ?_) p K
  have one {β : Type} {p : Prog Z₁ W₁ β} {p' : Prog Z₃ W₃ β} (u : (p.serve l (a K)).via g = (·, a K) <$> p'.via e) (K' : Vault G) (v : a K' = a K) :
      ∃ J : Prog Z W (β × Vault G), (((·, K') <$> p).serve l (a K)).via g = (fun y => (y, a y.2)) <$> J ∧
        ((·, { K' with keys := w K'.keys }) <$> p').via e = (fun y => (y.1, { y.2 with keys := w y.2.keys })) <$> J :=
    ⟨(·, K') <$> p'.via e, by rw [serve_map', Hop.via_map, u]; simp only [Functor.map_map, v], by rw [Hop.via_map, Functor.map_map]⟩
  have none {β : Type} (y : β) : ∃ J : Prog Z W (β × Vault G), ((pure (y, K) : Prog Z₁ W₁ _).serve l (a K)).via g = (fun y => (y, a y.2)) <$> J ∧
      (pure (y, { K with keys := w K.keys }) : Prog Z₃ W₃ _).via e = (fun y => (y.1, { y.2 with keys := w y.2.keys })) <$> J := ⟨pure (y, K), rfl, rfl⟩
  cases x with
  | ora z | side z => exact one (ora z _) K rfl
  | ask x => exact one (meet K x) K rfl
  | eval u => exact one (eval _ u _) K rfl
  | nonce i s => simp only [Kit.host]; split_ifs; exacts [none _, one (nonce ..) _ (noted ..)]
  | seeds i s th => simp only [Kit.host]; split_ifs; exacts [none _, one (seeds ..) K rfl]
  | fall j =>
    simp only [Kit.host]; split_ifs
    · exact none _
    have all (L : List (Party G × Source)) (s) : ((L.mapM fun x => c.opened K.keys j x.2).serve l s).via g =
        (fun d => (d, s ++ d.flatMap δ)) <$> (L.mapM fun x => c'.opened (w K.keys) j x.2).via e := by
      induction L generalizing s with
      | nil => simp only [List.mapM_nil]; exact congrArg (fun u => Prog.ret ([], u)) (List.append_nil s).symm
      | cons x L ih =>
        simp only [List.mapM_cons, serve_bind', Hop.via_bind, opened, ih, bind_map_left, _root_.map_bind]
        exact congrArg _ (funext fun z => congrArg _ (funext fun d => congrArg (fun u => Prog.ret (z :: d, u)) (by simp)))
    refine ⟨(c'.ring (w K.keys) j).via e >>= fun k => ((K.sources.filter (·.1 = j)).mapM fun x => c'.opened (w K.keys) j x.2).via e >>= fun d =>
      pure (k, { K with fallen := K.fallen ++ [j], draws := K.draws ++ d }), ?_, ?_⟩
    · simp only [serve_bind', Hop.via_bind, ring, all, bind_map_left, _root_.map_bind, map_pure, fell]; rfl
    · simp only [Hop.via_bind, _root_.map_bind, map_pure]; rfl

theorem pair_comm (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
/-- The routine for a call that is not refused. -/
def Kit.plain (c : Kit G W) (K : Vault G) : (x : Prim G) → Prog Z W x.Ans
  | .ora z | .side z => c.ora z | .ask x => c.meet K x | .eval u => c.eval K.keys u | .nonce i s => c.nonce K.keys i s
  | .seeds i s th => c.seeds K.keys i s th | .fall _ => pure 0
/-- The calls that keep the vault. -/
def Prim.Still : Prim G → Prop | .nonce .. | .seeds .. | .fall _ => False | _ => True
theorem serve_still (c : Kit G W) (K : Vault G) {p : Prims G α} (h : Only Prim.Still p) : p.serve c.host K = (·, K) <$> p.via (c.plain K) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih =>
    have : c.host x K = (·, K) <$> c.plain K x := by cases x <;> first | exact h.1.elim | rfl
    show c.host x K >>= _ = _ <$> (c.plain K x >>= _)
    rw [this, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y (h.2 y))
theorem nest_want (c : Kit G W) (K : Vault G) (i x) : Law.nest thinning c.host (.want i x) (shown K, K) =
    if K.Refuses i x then pure (x.junk, shown K, K) else (·, shown K, K.noted i x) <$> (primOf i x).via (c.plain K) := by
  by_cases u : i ∈ K.fallen
  · rw [if_pos (.inl u), Law.nest, thinning, if_pos (by simp [shown, u])]; rfl
  rw [Law.nest, thinning, if_neg (by simp [shown, u]), serve_map', Functor.map_map]
  have still (h : Only Prim.Still (primOf i x)) (n : ∀ s th, x ≠ .seeds s th) (e : K.noted i x = K) :
      (fun r : x.Ans × Vault G => (r.1, shown K, r.2)) <$> (primOf i x).serve c.host K =
        if K.Refuses i x then pure (x.junk, shown K, K) else (·, shown K, K.noted i x) <$> (primOf i x).via (c.plain K) := by
    rw [if_neg fun w => w.elim u fun ⟨s, th, w, _⟩ => n s th w, serve_still c K h, Functor.map_map, e]
  have one (y : Keyed G) : Only Prim.Still (using' y) := ⟨trivial, fun _ => trivial⟩
  have all (S l v) (f g : Party G → Party G) := MoulinMajority.Sealed.Only.mapM' (fun j => one (.mark l (f j) (g j) v)) (others S i)
  cases x with
  | nonce s =>
    rw [if_neg fun w => w.elim u fun ⟨_, _, w, _⟩ => nomatch w]
    simp only [primOf, Prog.serve, Prog.via, Kit.host, if_neg u, Kit.plain]
    show _ <$> ((_ <$> _) >>= pure) = _ <$> (_ >>= pure)
    rw [bind_pure, bind_pure, Functor.map_map]
  | seeds s th =>
    simp only [primOf, Prog.serve, Prog.via, Kit.host, Kit.plain]
    by_cases w : (i, s) ∈ K.sources
    · rw [if_neg (not_or.2 ⟨u, not_not.2 w⟩), if_neg fun v => v.elim u fun ⟨_, _, e, v⟩ => by cases e; exact v w]
      show _ <$> ((_ <$> _) >>= pure) = _ <$> (_ >>= pure)
      rw [bind_pure, bind_pure, Functor.map_map]; rfl
    · rw [if_pos (.inr w), if_pos (.inr ⟨s, th, rfl, w⟩)]; rfl
  | ora | hash | pub | runKey | tag => exact still ⟨trivial, fun _ => trivial⟩ nofun rfl
  | check | expects => exact still ((one _).map _) nofun rfl
  | due v S => exact still ((all S .view v id fun _ => i).map _) nofun rfl
  | close l v S last m =>
    refine still ((all S l v (fun _ => i) id).bind fun _ => (all S l v id fun _ => i).bind fun _ => ?_) nofun rfl
    cases last
    · exact ⟨trivial, fun _ => trivial⟩
    · exact (MoulinMajority.Sealed.Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => ⟨trivial, fun _ => trivial⟩
theorem nest_fall (c : Kit G W) (K : Vault G) (j) : Law.nest thinning c.host (.fall j) (shown K, K) =
    if j ∈ K.fallen then pure (K.ring j, shown K, K) else c.ring K.keys j >>= fun k =>
      (fun d => (k, update (shown K) j (some k), { K with fallen := K.fallen ++ [j], draws := K.draws ++ d })) <$>
        (K.sources.filter (·.1 = j)).mapM fun x => c.opened K.keys j x.2 := by
  split_ifs with u
  · rw [Law.nest, thinning, show (shown K, K).1 j = some (K.ring j) from if_pos u]; rfl
  · rw [Law.nest, thinning, show (shown K, K).1 j = none from if_neg u]
    show _ <$> (c.host (.fall j) K >>= _) = _
    simp only [Kit.host, if_neg u, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
    exact congrArg _ (funext fun k => rfl)
/-- The private cells that a call may reach through the vault. -/
inductive Reach (K : Vault G) : Point G → Cell G → Prop
  | key {y rid p} : Reach K (.keyed y (.run rid p)) (.key rid p)
  | echo {y a b v e} : Opened K.fallen (pairOf a b) → Reach K (.keyed y (.echo a b v e)) (.echo a b v e)
  | mark {y l a b v} : Reach K (.keyed y (.mark l a b v)) (.mark l a b v)
  | drawn {h s i} : i ∈ K.fallen → Reach K (.draw h s) (.drawn i s)
  | nonce {y i n z} : z ∈ K.draws → Reach K (.nonce y i n) (.nonce z.i z.s)
  | nearNonce {y i n z} : z ∈ K.draws → Reach K (.nonce y i n) (.beside z.i z.s (.nonce y i n))
  | secret {y i n z} : z ∈ K.draws → Reach K (.secret y i n) (.secret z.i z.s)
  | nearSecret {y i n z} : z ∈ K.draws → Reach K (.secret y i n) (.beside z.i z.s (.secret y i n))
  | seeds {y th i z} : z ∈ K.draws → Reach K (.seeds y th i) (.seeds z.i z.s th)
  | nearSeeds {y th i z} : z ∈ K.draws → Reach K (.seeds y th i) (.beside z.i z.s (.seeds y th i))
theorem ask_both {m m' : Type → Type 1} (K : Vault G) {rd : (c : Cell G) → m c.Ans} {rd' : (c : Cell G) → m' c.Ans} {rest : (x : Point G) → m x.Ans}
    {rest' : (x : Point G) → m' x.Ans} (P : (β : Type) → m β → m' β → Prop) (x : Point G) (h : ∀ c, Reach K x c → P _ (rd c) (rd' c))
    (h' : P _ (rest x) (rest' x)) : P _ (K.ask rd rest x) (K.ask rd' rest' x) := by
  cases x with
  | keyed y u =>
    simp only [Vault.ask]; split_ifs with w
    · cases u; exacts [h _ .key, h _ (.echo w.2.1), h _ .mark]
    · exact h'
  | draw y s =>
    simp only [Vault.ask]; generalize e : List.find? _ K.fallen = o; cases o
    exacts [h', h _ (.drawn (List.mem_of_find?_eq_some e))]
  | nonce y i n =>
    simp only [Vault.ask]; generalize e : List.find? _ K.draws = o; cases o
    · exact h'
    · simp only [Option.elim_some]; split_ifs
      exacts [h _ (.nonce (List.mem_of_find?_eq_some e)), h _ (.nearNonce (List.mem_of_find?_eq_some e))]
  | secret y i n =>
    simp only [Vault.ask]; generalize e : List.find? _ K.draws = o; cases o
    · exact h'
    · simp only [Option.elim_some]; split_ifs
      exacts [h _ (.secret (List.mem_of_find?_eq_some e)), h _ (.nearSecret (List.mem_of_find?_eq_some e))]
  | seeds y th i =>
    simp only [Vault.ask]; generalize e : List.find? _ K.draws = o; cases o
    · exact h'
    · simp only [Option.elim_some]; split_ifs
      exacts [h _ (.seeds (List.mem_of_find?_eq_some e)), h _ (.nearSeeds (List.mem_of_find?_eq_some e))]
  | _ => exact h'

/-! ## The levels -/
def base (x : Point G) : Low G x.Ans := look (.base x)
def cellOf : (u : Keyed G) → Cell G | .run rid p => .key rid p | .echo a b v e => .echo a b v e | .mark l a b v => .mark l a b v
def cellAs : (u : Keyed G) → (cellOf u).Ans → u.Ans | .run .., y => y | .echo .., y => y | .mark .., y => y
/-- The vault without its draws. -/
def bare (K : Vault G) : Vault G := { K with draws := [] }
/-- The calls under a draw. -/
def underDraw : Point G → Bool | .nonce .. | .secret .. => true | _ => false
/-- Keys and oracles. -/
def open₀ (G : Setup) : Kit G (Below G) where
  ora z := .ask (.inr z) .ret
  meet _ := base
  eval κ u := base (.keyed (κ.1 u.pair) u)
  drawn κ i s := base (.draw (κ.2 i) s)
  secret κ i s := do base (.secret (← base (.draw (κ.2 i) s)) i (s.1 % 2 ^ 64))
  nonce κ i s := do base (.nonce (← base (.draw (κ.2 i) s)) i (s.1 % 2 ^ 64))
  seeds κ i s th := do base (.seeds (← base (.secret (← base (.draw (κ.2 i) s)) i (s.1 % 2 ^ 64))) th i)
  ring κ i := pure (fun j => κ.1 (pairOf i j), κ.2 i)
/-- Pair keys and hedges are hidden until a fall. -/
def open₁ (G : Setup) : Kit G (Below G) := { open₀ G with
  meet K := (bare K).ask look base
  eval _ u := .ask (.inl (cellOf u)) fun y => .ret (cellAs u y)
  drawn _ i s := look (.drawn i s)
  secret _ i s := do base (.secret (← look (.drawn i s)) i (s.1 % 2 ^ 64))
  nonce _ i s := do base (.nonce (← look (.drawn i s)) i (s.1 % 2 ^ 64))
  seeds _ i s th := do base (.seeds (← base (.secret (← look (.drawn i s)) i (s.1 % 2 ^ 64))) th i) }
/-- Draws too. -/
def open₂ (G : Setup) : Kit G (Below G) := { open₁ G with
  meet K x := (if underDraw x then K else bare K).ask look base x
  secret _ i s := look (.secret i s)
  nonce _ i s := look (.nonce i s)
  seeds _ i s th := do base (.seeds (← look (.secret i s)) th i) }
/-- Secrets too. -/
def open₃ (G : Setup) : Kit G (Below G) := { open₂ G with
  meet K := K.ask look base
  seeds _ i s th := look (.seeds i s th) }
/-- The chance of a caller under the host of c. -/
def worth (c : Kit G (Below G)) (B : Caller (Prim.Ans (G := G))) : ℝ :=
  (avg (unif (Keys G)) fun κ => lazy (belowLaw G) (runOut (B ()) c.host { keys := κ }) (fun _ => none) true).toReal
theorem worth_thin (c : Kit G (Below G)) (B : Caller (Svc.Ans (G := G))) : worth c ((thin G).run B) =
    (Game.on (belowLaw G) (.draw (unif (Keys G)) fun κ => .ret ((), (fun _ => none), { keys := κ })) (Law.nest thinning c.host) fun b _ => pure b).chance B := by
  rw [worth, chance_on, thin_run]
  simp only [Many.runOut_twice]
  exact congrArg ENNReal.toReal (lazy_drawn ..).symm
/-- The cells of the games with tables. -/
abbrev At (G : Setup) := Cell G ⊕ Ora
open Many (Spot Up low lowLaw Ghost Fair)
/-- One call in P. -/
def Single (P : Z → Prop) (β : Type) (p : Prog Z W β) : Prop := ∃ z, ∃ f : W z → β, p = .ask z (fun y => .ret (f y)) ∧ P z
def side {K X : Type} {Y : X → Type} (c : Cell G) : Prog (Many.Ask Dig K X ⊕ At G) (Up Dig K Y (Below G)) c.Ans := .ask (.inr (.inl c)) .ret
/-- A host over the box gives the step from c to c'. -/
theorem near_of {K X : Type} {Y : X → Type} [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) {may fits : K → X → Prop} {d₀ : List K}
    (free : ∀ k ∉ d₀, ∀ x, may k x) (nd : d₀.Nodup) (r : Kit G (Up Dig K Y (Below G))) (p₀ : PMF β) (s₀ : β → Vault G)
    (ora : ∀ z, r.ora z = .ask (.inr (.inr z)) .ret) (meet : ∀ K x, Single (Many.isOpen · = true) _ (r.meet K x)) (quiet : r.Within (Many.isAsk · = false))
    {B : Caller (Prim.Ans (G := G))} {v : Gains} {m : ℕ} (hv : v.Bounds Prim.marked B)
    (fair : ∀ b, Fair may fits m (runOut (B ()) r.host (s₀ b)) ⟨d₀, [], []⟩ fun _ _ => True) (c : Bool → Kit G (Below G))
    (e : ∀ late, (avg p₀ fun b => lazy (lowLaw ν (belowLaw G)) (runOut (runOut (B ()) r.host (s₀ b)) (low may fits late) []) (fun _ => none) true) =
      avg (unif (Keys G)) fun κ => lazy (belowLaw G) (runOut (B ()) (c late).host { keys := κ }) (fun _ => none) true) :
    Near (worth (c false) B) (worth (c true) B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513) := by
  have := Many.hidden ν (belowLaw G) r.host p₀ s₀ free nd Prim.marked (fun q K u => ?_) (fun q K u => upto_only (quiet.host q K fun y w => ?_)) B v hv fair
  · have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
    rwa [card, show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 by norm_num, e, e] at this
  · cases q with
    | ora z => exact ⟨.inr (.inr z), fun y => y, by rw [Kit.host, ora]; rfl, rfl⟩
    | ask x =>
      obtain ⟨z, f, w, o⟩ := meet K x
      exact ⟨z, f, by rw [Kit.host, w]; rfl, o⟩
    | _ => cases u
  · subst w; exact absurd rfl u
/-- From one level to the next, for a caller with at most m nonces. -/
def Hides (c c' : Kit G (Below G)) : Prop := ∀ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ), v.Bounds Prim.marked B → Law.Calls Prim.draws (B ()) m →
  G.n * G.n + G.n ≤ m → Near (worth c B) (worth c' B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513)
end MoulinMajority.Adaptive.Sealed.OnBytes.Thin
