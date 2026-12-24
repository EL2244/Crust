import MoulinMajority.Sealed.Adaptive.Moves.Proof.Plan
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Labels
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesKeys
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesDraw
/-! # The service as a few plain calls, and the hosts that hide spare keys, draws and secrets level by level -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Many (runOut Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (Single pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}

/-- The spare keys and the hedge of a party. -/
abbrev Spares (G : Setup) := (Party G → Dig) × Dig
/-- A use of a spare key among the new parties R: a run key or a tag, or a late pad. -/
inductive Lock (G : Setup) | keyed (R : Finset (Party G)) (u : Keyed G) | pad (R : Finset (Party G)) (rid : Dig) (x : Party G × Party G)
abbrev Lock.Ans : Lock G → Type | keyed _ u => u.Ans | pad .. => Pad
def Lock.pair : Lock G → Party G × Party G | keyed _ u => u.pair | pad _ _ x => pairOf x.1 x.2
/-- Calls of H by the adversary and by others, calls of the two oracles, values under a spare key, nonces, seeds, coins, and the first fall of a party. -/
inductive Prim (G : Setup)
  | ora (z : Ora) | side (z : Ora) | ask (x : Spot G) | more (x : More G) | eval (u : Lock G) | nonce (i : Party G) (s : Source)
  | seeds (i : Party G) (s : Source) (th : Dig) | coins (i : Party G) (s : Source) (t : Deal G) (j : Party G) | fall (i : Party G)
abbrev Prim.Ans : Prim G → Type
  | ora z => z.Ans | side z => z.Ans | ask x => x.Ans | more x => x.Ans | eval u => u.Ans | nonce .. => Dig | seeds .. => Fin 64 → Dig
  | coins .. => Short | fall _ => Spares G
def Prim.marked : Prim G → Bool | ora _ | ask _ | more _ => true | _ => false
def Prim.draws : Prim G → Bool | nonce .. => true | _ => false
abbrev Prims (G : Setup) := Prog (Prim G) Prim.Ans
def prim (x : Prim G) : Prims G x.Ans := .ask x .ret
/-- The seeds of the KEM, the falls and draws, the keys that falls have shown, the ciphertexts with their secrets, and the pair keys that were formed. -/
structure Hand (G : Setup) where
  (seeds : Party G → Dig) (notes : Vault G := { keys := 0 }) (rings : Party G → Spares G := 0)
  (sends : List ((Party G × Source × Deal G × Party G) × Ct) := []) (kept : List ((Party G × Party G × Ct) × Bytes) := [])
  (keys : List ((Party G × Party G × Handle G) × Dig) := [])
/-- Nonces and seeds. -/
def secretly : (c : Cell G) → Prims G c.Ans
  | .nonce i s => prim (.nonce i s) | .seeds i s th => prim (.seeds i s th) | c => pure c.law.support_nonempty.some
namespace Hand
variable (W : Gear G) (F : Hand G)
def form (i : Party G) (F : Hand G) (x : Party G × Option (Handle G)) : Prims G (Hand G) := x.2.elim (pure F) fun h =>
  if (F.keys.lookup (i, x.1, h)).isSome then pure F else do
    let u ← prim (.more (.half ((F.kept.lookup (i, x.1, h.from i x.1)).getD (List.ofFn (0 : Short))) (h.input i x.1)))
    let v ← prim (.more (.half (List.ofFn (decaps W (F.seeds i) (h.from x.1 i))) (h.input x.1 i)))
    pure { F with keys := F.keys ++ [((i, x.1, h), joined u v)] }
def under (i j : Party G) (o : Option (Handle G)) (R : Finset (Party G)) (u : Keyed G) : Prims G u.Ans :=
  o.elim (prim (.eval (.keyed R u))) fun h => locked (fun y => prim (.ask y)) ((F.keys.lookup (i, j, h)).getD 0) o R u
def padded (i j : Party G) (o : Option (Handle G)) (R : Finset (Party G)) (rid : Dig) (x : Party G × Party G) : Prims G Pad :=
  o.elim (prim (.eval (.pad R rid x))) fun h => prim (.more (.pad ((F.keys.lookup (i, j, h)).getD 0) rid (marks o R x.1 x.2)))
/-- The state after a new ciphertext on the coins c. -/
def sent (x : Party G × Source × Deal G × Party G) (c : Short) : Ct × Hand G := let y := encaps W (publicKeys W F.seeds x.2.2.2) c
  (y.1, { F with sends := (x, y.1) :: F.sends, kept := F.kept ++ [((x.1, x.2.2.2, y.1), List.ofFn y.2)] })
def wish (i : Party G) : (x : Wish G) → Prims G (x.Ans × Hand G)
  | .old κ x => do
    let F ← ((peers i x).map fun j => (j, κ j)).foldlM (form W i) F
    (·, { F with notes := F.notes.noted i x }) <$>
      answering i κ (fun z => prim (.side z)) (fun y => prim (.ask y)) secretly (fun j => F.under i j (κ j) κ.new) x
  | .cts c => (·, F) <$> prim (.ask (.hash (.part c.bytes)))
  | .context parts ρ ρ' => (·, F) <$> prim (.more (.context parts ρ ρ'))
  | .send u t j => (F.sends.lookup (i, u, t, j)).elim (F.sent W (i, u, t, j) <$> prim (.coins i u t j)) fun c => pure (c, F)
  | .flow j h rid out R => do
    let F ← form W i F (j, h); let y ← F.under i j h R (.run rid (pairOf i j)); let x := if out then (i, j) else (j, i)
    pure (update (← prim (.ask (.streams y (nums h R x.1 x.2)))) .online (← F.padded i j h R rid x), F)
  | .wide u th => do (wideOf ·, F) <$> prim (.more (.wide (← prim (.more (.source ((← prim (.seeds i u th)) 0))))))
def store (i : Party G) (k : Spares G) : Store G := (k, { seed := F.seeds i, pk := publicKeys W F.seeds })
def fell (i : Party G) (k : Spares G) : Hand G := { F with notes.fallen := F.notes.fallen ++ [i], rings := update F.rings i k }
end Hand
def thinning (W : Gear G) : (x : Svc G) → Hand G → Prims G (x.Ans × Hand G)
  | .ora z, F => .ask (.ora z) fun y => .ret (y, F)
  | .side z, F => .ask (.side z) fun y => .ret (y, F)
  | .ask x, F => .ask (.ask x) fun y => .ret (y, F)
  | .more x, F => .ask (.more x) fun y => .ret (y, F)
  | .pk j, F => pure (publicKeys W F.seeds j, F)
  | .fall i, F => if i ∈ F.notes.fallen then pure (F.store W i (F.rings i), F) else .ask (.fall i) fun k => .ret (F.store W i k, F.fell i k)
  | .wish i x, F => if Refused F.notes i x then pure (x.junk, F) else F.wish W i x
def thin (W : Gear G) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Prim.Ans (G := G)) Bool where
  σ := Hand G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := .draw (unif (Party G → Dig)) fun x => .ret ((), { seeds := x })
  host x s := alone (thinning W x s)
  last b _ := pure b
theorem thin_run (W : Gear G) (B) : (thin W).run B () = .draw (unif (Party G → Dig)) fun x => runOut (B ()) (thinning W) { seeds := x } := by
  rw [← MoulinMajority.Sealed.aside_alone (thin W).ν (Prog.draw ..), MoulinMajority.Sealed.alone]
  refine congrArg (aside _) (congrArg (Prog.draw _) (funext fun x => ?_))
  refine Eq.symm ((Hop.via_bind _ ((B ()).serve (thinning W) { seeds := x }) _).trans ?_)
  rw [Hop.via_serve]; rfl

/-! ## Calls of OnBytes/Process from routines -/
section
variable {i : Party G} {κ : Ring G} {ora : (z : Ora) → Prog Z U z.Ans} {pub : (x : Spot G) → Prog Z U x.Ans} {rd rd' : (c : Cell G) → Prog Z U c.Ans}
  {key key' : Party G → (u : Keyed G) → Prog Z U u.Ans}
theorem answering_via {Z' : Type} {U' : Z' → Type} (r : (z : Z) → Prog Z' U' (U z)) (x : Want G) : (answering i κ ora pub rd key x).via r =
    answering i κ (fun z => (ora z).via r) (fun x => (pub x).via r) (fun c => (rd c).via r) (fun j u => (key j u).via r) x := by
  cases x with
  | pub | check | expects => exact Hop.via_map ..
  | due => simp only [answering, Hop.via_map, via_mapM]
  | close l v s last m => cases last <;> simp only [answering, Hop.via_bind, via_mapM, if_true, Bool.false_eq_true, if_false] <;> rfl
  | _ => rfl
theorem mapM_same {A : Type} {f f' : A → Prog Z U α} {l : List A} (h : ∀ a ∈ l, f a = f' a) : l.mapM f = l.mapM f' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons, h a (.head _), ih fun b u => h b (.tail _ u)]
theorem answering_same (x : Want G) (n : ∀ s, rd (.nonce i s) = rd' (.nonce i s)) (d : ∀ s th, rd (.seeds i s th) = rd' (.seeds i s th))
    (h : ∀ j ∈ peers i x, ∀ u : Keyed G, u.pair = pairOf i j → key j u = key' j u) : answering i κ ora pub rd key x = answering i κ ora pub rd' key' x := by
  cases x with
  | nonce => exact n _
  | seeds => exact d ..
  | runKey j | tag j => exact h j (.head _) _ rfl
  | check j | expects _ j => exact congrArg (_ <$> ·) (h j (.head _) _ (pair_comm ..))
  | due => exact congrArg (_ <$> ·) (mapM_same fun j u => h j u _ (pair_comm ..))
  | close l v s =>
    simp only [answering]
    rw [mapM_same (l := others s i) fun j u => h j u (.mark l i j v) rfl, mapM_same (l := others s i) fun j u => h j u (.mark l j i v) (pair_comm ..)]
  | _ => rfl
theorem only_answering {P : Z → Prop} (x : Want G) (a : ∀ z, Only P (ora z)) (b : ∀ x, Only P (pub x)) (n : ∀ s, x = .nonce s → Only P (rd (.nonce i s)))
    (d : ∀ s th, x = .seeds s th → Only P (rd (.seeds i s th))) (h : ∀ j u, Only P (key j u)) : Only P (answering i κ ora pub rd key x) := by
  cases x with
  | ora => exact a _
  | hash => exact b _
  | pub => exact (b _).map _
  | nonce => exact n _ rfl
  | seeds => exact d _ _ rfl
  | runKey | tag => exact h ..
  | check | expects => exact (h ..).map _
  | due v => exact (Only.mapM' (fun j => h j (.mark .view j i v)) _).map _
  | close l v s last m =>
    refine (Only.mapM' (fun j => h j (.mark l i j v)) _).bind fun _ => (Only.mapM' (fun j => h j (.mark l j i v)) _).bind fun _ => ?_
    cases last
    · exact (b _).bind fun _ => trivial
    · exact (Only.mapM' (fun y : Party G × Mark => b (.markHash v (number κ.new y.1) (number κ.new i) y.2)) _).bind fun _ => (b _).bind fun _ => trivial
end
theorem only_form {P : Prim G → Prop} (W : Gear G) (a : ∀ x, P (.more x)) (i F x) : Only P (Hand.form W i F x) := by
  obtain ⟨j, _ | h⟩ := x
  · trivial
  · simp only [Hand.form, Option.elim_some]; split_ifs
    exacts [trivial, ⟨a _, fun _ => ⟨a _, fun _ => trivial⟩⟩]
theorem only_forms {P : Prim G → Prop} (W : Gear G) (a : ∀ x, P (.more x)) (i) (l : List _) (F) : Only P (l.foldlM (Hand.form W i) F) := by
  induction l generalizing F with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (only_form W a ..).bind ih
theorem only_under {P : Prim G → Prop} (a : ∀ x, P (.ask x)) (b : ∀ u, P (.eval u)) (F : Hand G) (i j o R u) : Only P (F.under i j o R u) := by
  cases o; exacts [⟨b _, fun _ => trivial⟩, by cases u <;> exact ⟨a _, fun _ => trivial⟩]
theorem only_padded {P : Prim G → Prop} (a : ∀ x, P (.more x)) (b : ∀ u, P (.eval u)) (F : Hand G) (i j o R rid x) : Only P (F.padded i j o R rid x) := by
  cases o; exacts [⟨b _, fun _ => trivial⟩, ⟨a _, fun _ => trivial⟩]

/-! ## Hosts from routines -/
/-- How a host reads H, a point for a caller, values under spare keys, draws and what they give, and the keys of a party that falls. -/
structure Kit (G : Setup) {Z : Type} (U : Z → Type) where
  ora : (z : Ora) → Prog Z U z.Ans
  meet : Vault G → (x : Spot G) → Prog Z U x.Ans
  more : Vault G → (x : More G) → Prog Z U x.Ans
  eval : Keys G → (u : Lock G) → Prog Z U u.Ans
  (drawn secret nonce : Keys G → Party G → Source → Prog Z U Dig)
  seeds : Keys G → Party G → Source → Dig → Prog Z U (Fin 64 → Dig)
  coins : Keys G → Party G → Source → Deal G → Party G → Prog Z U Short
  ring : Keys G → Party G → Prog Z U (Spares G)
variable (c : Kit G U)
def Kit.opened (κ : Keys G) (j : Party G) (s : Source) : Prog Z U (Drawn G) := do pure ⟨j, s, ← c.drawn κ j s, ← c.secret κ j s⟩
def Kit.host : (x : Prim G) → Vault G → Prog Z U (x.Ans × Vault G)
  | .ora z, K | .side z, K => (·, K) <$> c.ora z
  | .ask x, K => (·, K) <$> c.meet K x
  | .more x, K => (·, K) <$> c.more K x
  | .eval u, K => (·, K) <$> c.eval K.keys u
  | .nonce i s, K => if i ∈ K.fallen then pure (0, K) else (·, K.noted i (.nonce s)) <$> c.nonce K.keys i s
  | .seeds i s th, K => if i ∈ K.fallen ∨ (i, s) ∉ K.sources then pure (0, K) else (·, K) <$> c.seeds K.keys i s th
  | .coins i s t j, K => if i ∈ K.fallen ∨ (i, s) ∉ K.sources then pure (0, K) else (·, K) <$> c.coins K.keys i s t j
  | .fall j, K => if j ∈ K.fallen then pure (0, K) else do
      let k ← c.ring K.keys j
      let l ← (K.sources.filter (·.1 = j)).mapM fun x => c.opened K.keys j x.2
      pure (k, { K with fallen := K.fallen ++ [j], draws := K.draws ++ l })
/-- All routines but meet and more make calls in P alone. -/
structure Kit.Within (P : Z → Prop) : Prop where
  (ora : ∀ z, Only P (c.ora z)) (eval : ∀ κ u, Only P (c.eval κ u)) (drawn : ∀ κ i s, Only P (c.drawn κ i s)) (secret : ∀ κ i s, Only P (c.secret κ i s))
  (nonce : ∀ κ i s, Only P (c.nonce κ i s)) (seeds : ∀ κ i s th, Only P (c.seeds κ i s th)) (coins : ∀ κ i s t j, Only P (c.coins κ i s t j))
  (ring : ∀ κ i, Only P (c.ring κ i))
variable {c}
theorem Kit.Within.host {P : Z → Prop} (h : c.Within P) (x : Prim G) (K) (u : ∀ y, x = .ask y → Only P (c.meet K y)) (u' : ∀ y, x = .more y → Only P (c.more K y)) :
    Only P (c.host x K) := by
  cases x with
  | ora z | side z => exact (h.ora z).map _
  | ask x => exact (u x rfl).map _
  | more x => exact (u' x rfl).map _
  | eval u => exact (h.eval ..).map _
  | nonce i s => rw [Kit.host]; split_ifs; exacts [trivial, (h.nonce ..).map _]
  | seeds i s th => rw [Kit.host]; split_ifs; exacts [trivial, (h.seeds ..).map _]
  | coins i s t j => rw [Kit.host]; split_ifs; exacts [trivial, (h.coins ..).map _]
  | fall j =>
    rw [Kit.host]; split_ifs
    · trivial
    have one (s) : Only P (c.opened K.keys j s) := (h.drawn ..).bind fun _ => (h.secret ..).bind fun _ => trivial
    exact (h.ring ..).bind fun _ => (Only.mapM' (fun _ => one _) _).bind fun _ => trivial
/-- A host over calls that l answers, with a list in its state, and a host over oracles take the same steps. -/
theorem Kit.joint {Z₁ Z₂ Z₃ A : Type} {W₁ : Z₁ → Type} {W₂ : Z₂ → Type} {W₃ : Z₃ → Type} (c : Kit G W₁) (c' : Kit G W₃)
    (l : (y : Z₁) → List A → Prog Z₂ W₂ (W₁ y × List A)) (g : (z : Z₂) → Prog Z U (W₂ z)) (e : (z : Z₃) → Prog Z U (W₃ z))
    (a : Vault G → List A) (w : Keys G → Keys G) (ρ : Party G → List A) (δ : Drawn G → List A)
    (ora : ∀ z s, ((c.ora z).serve l s).via g = (·, s) <$> (c'.ora z).via e)
    (meet : ∀ K x, ((c.meet K x).serve l (a K)).via g = (·, a K) <$> (c'.meet { K with keys := w K.keys } x).via e)
    (more : ∀ K x, ((c.more K x).serve l (a K)).via g = (·, a K) <$> (c'.more { K with keys := w K.keys } x).via e)
    (eval : ∀ κ u s, ((c.eval κ u).serve l s).via g = (·, s) <$> (c'.eval (w κ) u).via e)
    (nonce : ∀ κ i x s, ((c.nonce κ i x).serve l s).via g = (·, s) <$> (c'.nonce (w κ) i x).via e)
    (seeds : ∀ κ i x th s, ((c.seeds κ i x th).serve l s).via g = (·, s) <$> (c'.seeds (w κ) i x th).via e)
    (coins : ∀ κ i x t j s, ((c.coins κ i x t j).serve l s).via g = (·, s) <$> (c'.coins (w κ) i x t j).via e)
    (ring : ∀ κ j s, ((c.ring κ j).serve l s).via g = (·, s ++ ρ j) <$> (c'.ring (w κ) j).via e)
    (opened : ∀ κ j x s, ((c.opened κ j x).serve l s).via g = (fun z => (z, s ++ δ z)) <$> (c'.opened (w κ) j x).via e)
    (noted : ∀ K x, a { K with sources := x } = a K)
    (fell : ∀ K j d, a { K with fallen := K.fallen ++ [j], draws := K.draws ++ d } = a K ++ ρ j ++ d.flatMap δ) (p : Prims G α) (K : Vault G) :
    (runOut (runOut p c.host K) l (a K)).via g = (runOut p c'.host { K with keys := w K.keys }).via e := by
  refine Many.runOut_joint (b := fun K : Vault G => { K with keys := w K.keys }) (fun x K => ?_) p K
  have one {β : Type} {p : Prog Z₁ W₁ β} {p' : Prog Z₃ W₃ β} (u : (p.serve l (a K)).via g = (·, a K) <$> p'.via e) (K' : Vault G) (v : a K' = a K) :
      ∃ J : Prog Z U (β × Vault G), (((·, K') <$> p).serve l (a K)).via g = (fun y => (y, a y.2)) <$> J ∧
        ((·, { K' with keys := w K'.keys }) <$> p').via e = (fun y => (y.1, { y.2 with keys := w y.2.keys })) <$> J :=
    ⟨(·, K') <$> p'.via e, by rw [serve_map', Hop.via_map, u]; simp only [Functor.map_map, v], by rw [Hop.via_map, Functor.map_map]⟩
  have none {β : Type} (y : β) : ∃ J : Prog Z U (β × Vault G), ((pure (y, K) : Prog Z₁ W₁ _).serve l (a K)).via g = (fun y => (y, a y.2)) <$> J ∧
      (pure (y, { K with keys := w K.keys }) : Prog Z₃ W₃ _).via e = (fun y => (y.1, { y.2 with keys := w y.2.keys })) <$> J := ⟨pure (y, K), rfl, rfl⟩
  cases x with
  | ora z | side z => exact one (ora z _) K rfl
  | ask x => exact one (meet K x) K rfl
  | more x => exact one (more K x) K rfl
  | eval u => exact one (eval _ u _) K rfl
  | nonce i s => simp only [Kit.host]; split_ifs; exacts [none _, one (nonce ..) _ (noted ..)]
  | seeds i s th => simp only [Kit.host]; split_ifs; exacts [none _, one (seeds ..) K rfl]
  | coins i s t j => simp only [Kit.host]; split_ifs; exacts [none _, one (coins ..) K rfl]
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

/-- The routine for a call that is not refused. -/
def Kit.plain (c : Kit G U) (K : Vault G) : (x : Prim G) → Prog Z U x.Ans
  | .ora z | .side z => c.ora z | .ask x => c.meet K x | .more x => c.more K x | .eval u => c.eval K.keys u | .nonce i s => c.nonce K.keys i s
  | .seeds i s th => c.seeds K.keys i s th | .coins i s t j => c.coins K.keys i s t j | .fall _ => pure 0
/-- The calls that keep the vault and are not refused. -/
def Prim.Still (K : Vault G) : Prim G → Prop
  | .nonce .. | .fall _ => False | .seeds i s _ | .coins i s .. => ¬ (i ∈ K.fallen ∨ (i, s) ∉ K.sources) | _ => True
theorem serve_still (c : Kit G U) (K : Vault G) {p : Prims G α} (h : Only (Prim.Still K) p) : p.serve c.host K = (·, K) <$> p.via (c.plain K) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih =>
    have : c.host x K = (·, K) <$> c.plain K x := by cases x <;> first | exact h.1.elim | rfl | exact if_neg h.1
    show c.host x K >>= _ = _ <$> (c.plain K x >>= _)
    rw [this, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y (h.2 y))
/-- The vault after a wish. -/
def after (K : Vault G) (i : Party G) : Wish G → Vault G | .old _ x => K.noted i x | _ => K
/-- The notes of the layer are those of the vault. -/
structure Noted (F : Hand G) (K : Vault G) : Prop where
  (fallen : F.notes.fallen = K.fallen) (sources : F.notes.sources = K.sources) (rings : ∀ i ∈ K.fallen, F.rings i = K.ring i)
theorem Noted.refused {F : Hand G} {K} (h : Noted F K) (i x) : Refused F.notes i x ↔ Refused K i x := by unfold Refused; rw [h.fallen, h.sources]
theorem Noted.fell {F : Hand G} {K : Vault G} (h : Noted F K) (j d) :
    Noted (F.fell j (K.ring j)) { K with fallen := K.fallen ++ [j], draws := K.draws ++ d } := by
  refine ⟨congrArg (· ++ [j]) h.fallen, h.sources, fun i u => ?_⟩
  by_cases e : i = j
  · subst e; exact update_self ..
  · exact (update_of_ne e ..).trans (h.rings i (by simpa [e] using u))
variable (W : Gear G) (c) {F : Hand G} {K : Vault G}
theorem nest_wish (h : Noted F K) (i x) : Law.nest (thinning W) c.host (.wish i x) (F, K) =
    if Refused K i x then pure (x.junk, F, K) else (fun y => (y.1, y.2, after K i x)) <$> (F.wish W i x).via (c.plain K) := by
  by_cases u : Refused K i x
  · rw [if_pos u, Law.nest, thinning, if_pos ((h.refused i x).2 u)]; rfl
  rw [if_neg u, Law.nest, thinning, if_neg fun v => u ((h.refused i x).1 v)]
  have still (o : Only (Prim.Still K) (F.wish W i x)) (e : after K i x = K) :
      (fun r : (x.Ans × Hand G) × Vault G => (r.1.1, r.1.2, r.2)) <$> (F.wish W i x).serve c.host K =
        (fun y => (y.1, y.2, after K i x)) <$> (F.wish W i x).via (c.plain K) := by
    rw [serve_still c K o, Functor.map_map, e]
  have under (F : Hand G) := only_under (P := Prim.Still K) (fun _ => trivial) (fun _ => trivial) F i
  cases x with
  | cts | context => exact still ⟨trivial, fun _ => trivial⟩ rfl
  | wide => exact still ⟨u, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩ rfl
  | send s t j =>
    refine still ?_ rfl
    rw [Hand.wish]; cases F.sends.lookup (i, s, t, j)
    exacts [⟨u, fun _ => trivial⟩, trivial]
  | flow j o rid out R =>
    exact still ((only_form W (fun _ => trivial) ..).bind fun _ => (under ..).bind fun _ => ⟨trivial, fun _ =>
      (only_padded (fun _ => trivial) (fun _ => trivial) ..).bind fun _ => trivial⟩) rfl
  | old κ x =>
    by_cases n : ∃ s, x = .nonce s
    · obtain ⟨s, rfl⟩ := n
      show _ <$> (c.host (.nonce i s) K >>= _) = _ <$> (c.nonce K.keys i s >>= _)
      rw [Kit.host, if_neg fun v => u (.inl v), bind_map_left, _root_.map_bind, _root_.map_bind]; rfl
    refine still ((only_forms W (fun _ => trivial) ..).bind fun _ => (only_answering x (fun _ => by exact ⟨trivial, fun _ => trivial⟩)
      (fun _ => by exact ⟨trivial, fun _ => trivial⟩) (fun s e => (n ⟨s, e⟩).elim) (fun s th e => by subst e; exact ⟨not_or.2 (not_or.1 u), fun _ => trivial⟩)
      fun _ _ => under ..).map _) ?_
    cases x <;> first | rfl | exact (n ⟨_, rfl⟩).elim
theorem nest_fall (h : Noted F K) (j) : Law.nest (thinning W) c.host (.fall j) (F, K) =
    if j ∈ K.fallen then pure (F.store W j (K.ring j), F, K) else c.ring K.keys j >>= fun k =>
      (fun d => (F.store W j k, F.fell j k, { K with fallen := K.fallen ++ [j], draws := K.draws ++ d })) <$>
        (K.sources.filter (·.1 = j)).mapM fun x => c.opened K.keys j x.2 := by
  split_ifs with u
  · rw [Law.nest, thinning, if_pos (h.fallen ▸ u), h.rings j u]; rfl
  · rw [Law.nest, thinning, if_neg (h.fallen ▸ u)]
    show _ <$> (c.host (.fall j) K >>= _) = _
    simp only [Kit.host, if_neg u, _root_.map_bind, LawfulMonad.bind_assoc, pure_bind]
    exact congrArg _ (funext fun k => (LawfulMonad.bind_pure_comp ..))

/-! ## Calls under values that falls have shown -/
theorem facing_own {f : Finset (Party G) → Party G → Party G → Labels G} (swap : ∀ {a b R R'}, a ≠ b → f R a b ≠ f R' b a) (R a b) :
    (a, b) = facing f (pairOf a b) (f R a b) := by
  unfold facing pairOf
  rcases le_total a b with l | l
  · simp only [min_eq_left l, max_eq_right l]; split_ifs with u
    · obtain ⟨R', u⟩ := u
      obtain rfl : a = b := of_not_not fun n => swap n u
      rfl
    · rfl
  · simp only [min_eq_right l, max_eq_left l]; exact (if_pos ⟨R, rfl⟩).symm
theorem pair_facing (f : Finset (Party G) → Party G → Party G → Labels G) (i j n) : let x := facing f (pairOf i j) n; pairOf x.1 x.2 = pairOf i j := by
  have : pairOf (pairOf i j).1 (pairOf i j).2 = pairOf i j := by unfold pairOf; rcases le_total i j with l | l <;> simp [l]
  unfold facing; split_ifs; exacts [(pair_comm ..).trans this, this]
section
variable {m m' : Type → Type 1} (K : Vault G) (rd : (c : Cell G) → m c.Ans) (rx : (c : Extra G) → m c.Ans)
def spareAt (p : Party G × Party G) : (u : Keying G) → m u.Ans
  | .run rid n => rx (.run none rid p n) | .echo n v e => let x := facing (marks none) p n; rx (.echo none x.1 x.2 n v e)
  | .mark l n v => let x := facing (nums none) p n; rx (.mark none l x.1 x.2 n v)
/-- A call under a spare key, a hedge, a draw or a secret that was shown reads private values. -/
def meeting : (x : Spot G) → m x.Ans := Vault.ask K rd fun
  | .keyed y u => (Vault.spare K y).elim (rd (.base (.keyed y u))) fun p => spareAt rx p u
  | x => rd (.base x)
/-- The same for late pads. -/
def further : (x : More G) → m x.Ans
  | .pad y rid n => (Vault.spare K y).elim (rx (.base (.pad y rid n))) fun p => let x := facing (marks none) p n; rx (.pad none rid x.1 x.2 n)
  | x => rx (.base x)
/-- The private cells that a call may reach through the vault. -/
inductive Reach (K : Vault G) : Spot G → Cell G → Prop
  | drawn {h s i} : i ∈ K.fallen → Reach K (.draw h s) (.drawn i s)
  | nonce {y i n z} : z ∈ K.draws → Reach K (.nonce y i n) (.nonce z.i z.s)
  | nearNonce {y i n z} : z ∈ K.draws → Reach K (.nonce y i n) (.beside z.i z.s (.nonce y i n))
  | secret {y i n z} : z ∈ K.draws → Reach K (.secret y i n) (.secret z.i z.s)
  | nearSecret {y i n z} : z ∈ K.draws → Reach K (.secret y i n) (.beside z.i z.s (.secret y i n))
  | seeds {y th i z} : z ∈ K.draws → Reach K (.seeds y th i) (.seeds z.i z.s th)
  | nearSeeds {y th i z} : z ∈ K.draws → Reach K (.seeds y th i) (.beside z.i z.s (.seeds y th i))
/-- The cells under spare keys. -/
inductive Spared : Extra G → Prop
  | run {rid p n} : Spared (.run none rid p n) | echo {a b n v e} : Spared (.echo none a b n v e) | mark {l a b n v} : Spared (.mark none l a b n v)
  | pad {rid a b n} : Spared (.pad none rid a b n)
variable {rd rx} {rd' : (c : Cell G) → m' c.Ans} {rx' : (c : Extra G) → m' c.Ans} (P : (β : Type) → m β → m' β → Prop)
theorem meeting_both (x : Spot G) (h : ∀ c, Reach K x c → P _ (rd c) (rd' c)) (h' : P _ (rd (.base x)) (rd' (.base x))) (h'' : ∀ c, Spared c → P _ (rx c) (rx' c)) :
    P _ (meeting K rd rx x) (meeting K rd' rx' x) := by
  cases x with
  | keyed y u =>
    simp only [meeting, Vault.ask]; cases Vault.spare K y
    · exact h'
    · cases u; exacts [h'' _ .run, h'' _ .echo, h'' _ .mark]
  | draw y s =>
    simp only [meeting, Vault.ask]; generalize e : List.find? _ K.fallen = o; cases o
    exacts [h', h _ (.drawn (List.mem_of_find?_eq_some e))]
  | nonce y i n =>
    simp only [meeting, Vault.ask]; generalize e : List.find? _ K.draws = o; cases o
    · exact h'
    · simp only [Option.elim_some]; split_ifs
      exacts [h _ (.nonce (List.mem_of_find?_eq_some e)), h _ (.nearNonce (List.mem_of_find?_eq_some e))]
  | secret y i n =>
    simp only [meeting, Vault.ask]; generalize e : List.find? _ K.draws = o; cases o
    · exact h'
    · simp only [Option.elim_some]; split_ifs
      exacts [h _ (.secret (List.mem_of_find?_eq_some e)), h _ (.nearSecret (List.mem_of_find?_eq_some e))]
  | seeds y th i =>
    simp only [meeting, Vault.ask]; generalize e : List.find? _ K.draws = o; cases o
    · exact h'
    · simp only [Option.elim_some]; split_ifs
      exacts [h _ (.seeds (List.mem_of_find?_eq_some e)), h _ (.nearSeeds (List.mem_of_find?_eq_some e))]
  | _ => exact h'
theorem further_both (x : More G) (h' : P _ (rx (.base x)) (rx' (.base x))) (h'' : ∀ c, Spared c → P _ (rx c) (rx' c)) : P _ (further K rx x) (further K rx' x) := by
  cases x with
  | pad y rid n => simp only [further]; cases Vault.spare K y; exacts [h', h'' _ .pad]
  | _ => exact h'
end

/-! ## The levels -/
def base (x : Spot G) : Low G x.Ans := look (.base x)
def spareOf : (u : Lock G) → Extra G
  | .keyed R (.run rid p) => .run none rid p (rising none R p) | .keyed R (.echo a b v e) => .echo none a b (marks none R a b) v e
  | .keyed R (.mark l a b v) => .mark none l a b (nums none R a b) v | .pad R rid x => .pad none rid x.1 x.2 (marks none R x.1 x.2)
def spareAs : (u : Lock G) → (spareOf u).Ans → u.Ans | .keyed _ (.run ..), y => y | .keyed _ (.echo ..), y => y | .keyed _ (.mark ..), y => y | .pad .., y => y
/-- The calls under a draw. -/
def underDraw : Spot G → Bool | .nonce .. | .secret .. => true | _ => false
/-- Keys and oracles. -/
def open₀ (G : Setup) : Kit G (Below G) where
  ora z := .ask (.inr z) .ret
  meet _ := base
  more _ x := peek (.base x)
  eval κ | .keyed R u => locked base (κ.1 u.pair) none R u | .pad R rid x => peek (.base (.pad (κ.1 (pairOf x.1 x.2)) rid (marks none R x.1 x.2)))
  drawn κ i s := base (.draw (κ.2 i) s)
  secret κ i s := do base (.secret (← base (.draw (κ.2 i) s)) i (s.1 % 2 ^ 64))
  nonce κ i s := do base (.nonce (← base (.draw (κ.2 i) s)) i (s.1 % 2 ^ 64))
  seeds κ i s th := do base (.seeds (← base (.secret (← base (.draw (κ.2 i) s)) i (s.1 % 2 ^ 64))) th (G.point i))
  coins κ i s t j := do peek (.base (.coins (← base (.secret (← base (.draw (κ.2 i) s)) i (s.1 % 2 ^ 64))) t i j))
  ring κ i := pure (fun j => κ.1 (pairOf i j), κ.2 i)
/-- Spare keys and hedges are hidden until a fall. -/
def open₁ (G : Setup) : Kit G (Below G) := { open₀ G with
  meet K := meeting (Thin.bare K) look peek
  more K := further K peek
  eval _ u := .ask (.inl (.inr (spareOf u))) fun y => .ret (spareAs u y)
  drawn _ i s := look (.drawn i s)
  secret _ i s := do base (.secret (← look (.drawn i s)) i (s.1 % 2 ^ 64))
  nonce _ i s := do base (.nonce (← look (.drawn i s)) i (s.1 % 2 ^ 64))
  seeds _ i s th := do base (.seeds (← base (.secret (← look (.drawn i s)) i (s.1 % 2 ^ 64))) th (G.point i))
  coins _ i s t j := do peek (.base (.coins (← base (.secret (← look (.drawn i s)) i (s.1 % 2 ^ 64))) t i j)) }
/-- Draws too. -/
def open₂ (G : Setup) : Kit G (Below G) := { open₁ G with
  meet K x := meeting (if underDraw x then K else Thin.bare K) look peek x
  secret _ i s := look (.secret i s)
  nonce _ i s := look (.nonce i s)
  seeds _ i s th := do base (.seeds (← look (.secret i s)) th (G.point i))
  coins _ i s t j := do peek (.base (.coins (← look (.secret i s)) t i j)) }
/-- Secrets too. -/
def open₃ (G : Setup) : Kit G (Below G) := { open₂ G with
  meet K := meeting K look peek
  more K
    | .coins y t i j => (K.draws.find? (·.secret = y)).elim (peek (.base (.coins y t i j))) fun z =>
        if i = z.i then peek (.coins z.i z.s t j) else peek (.beside z.i z.s (.coins y t i j))
    | x => further K peek x
  seeds _ i s th := look (.seeds i s th)
  coins _ i s t j := peek (.coins i s t j) }
/-- The chance of a caller under the host of c. -/
def worth (c : Kit G (Below G)) (B : Caller (Prim.Ans (G := G))) : ℝ :=
  (avg (unif (Keys G)) fun κ => lazy (belowLaw G) (runOut (B ()) c.host { keys := κ }) (fun _ => none) true).toReal
theorem worth_thin (c : Kit G (Below G)) (B : Caller (Svc.Ans (G := G))) : worth c ((thin W).run B) = (avg (unif (Keys G)) fun κ => avg (unif (Party G → Dig)) fun x =>
    lazy (belowLaw G) (runOut (B ()) (Law.nest (thinning W) c.host) ({ seeds := x }, { keys := κ })) (fun _ => none) true).toReal := by
  rw [worth, thin_run]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun κ => (lazy_drawn ..).trans (congrArg _ (funext fun x => ?_))))
  rw [← Many.runOut_twice]; rfl
/-- The cells of the games with tables. -/
abbrev At (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
def side {K X : Type} {Y : X → Type} (c : Cell G) : Prog (Many.Ask Dig K X ⊕ At G) (Up Dig K Y (Below G)) c.Ans := .ask (.inr (.inl (.inl c))) .ret
def far {K X : Type} {Y : X → Type} (c : Extra G) : Prog (Many.Ask Dig K X ⊕ At G) (Up Dig K Y (Below G)) c.Ans := .ask (.inr (.inl (.inr c))) .ret
/-- A host over the box gives the step from c to c'. -/
theorem near_of {K X : Type} {Y : X → Type} [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) {may fits : K → X → Prop} {d₀ : List K}
    (free : ∀ k ∉ d₀, ∀ x, may k x) (nd : d₀.Nodup) (r : Kit G (Up Dig K Y (Below G))) (p₀ : PMF β) (s₀ : β → Vault G)
    (ora : ∀ z, r.ora z = .ask (.inr (.inr z)) .ret) (meet : ∀ K x, Single (Many.isOpen · = true) _ (r.meet K x))
    (more : ∀ K x, Single (Many.isOpen · = true) _ (r.more K x)) (quiet : r.Within (Many.isAsk · = false))
    {B : Caller (Prim.Ans (G := G))} {v : Gains} {m : ℕ} (hv : v.Bounds Prim.marked B)
    (fair : ∀ b, Fair may fits m (runOut (B ()) r.host (s₀ b)) ⟨d₀, [], []⟩ fun _ _ => True) (c : Bool → Kit G (Below G))
    (e : ∀ late, (avg p₀ fun b => lazy (lowLaw ν (belowLaw G)) (runOut (runOut (B ()) r.host (s₀ b)) (low may fits late) []) (fun _ => none) true) =
      avg (unif (Keys G)) fun κ => lazy (belowLaw G) (runOut (B ()) (c late).host { keys := κ }) (fun _ => none) true) :
    Near (worth (c false) B) (worth (c true) B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513) := by
  have := Many.hidden ν (belowLaw G) r.host p₀ s₀ free nd Prim.marked (fun q K u => ?_)
    (fun q K u => upto_only (quiet.host q K (fun y w => ?_) fun y w => ?_)) B v hv fair
  · have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
    rwa [card, show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 by norm_num, e, e] at this
  · cases q with
    | ora z => exact ⟨.inr (.inr z), fun y => y, by rw [Kit.host, ora]; rfl, rfl⟩
    | ask x =>
      obtain ⟨z, f, w, o⟩ := meet K x
      exact ⟨z, f, by rw [Kit.host, w]; rfl, o⟩
    | more x =>
      obtain ⟨z, f, w, o⟩ := more K x
      exact ⟨z, f, by rw [Kit.host, w]; rfl, o⟩
    | _ => cases u
  · subst w; exact absurd rfl u
  · subst w; exact absurd rfl u
/-- From one level to the next, for a caller with at most m nonces. -/
def Hides (c c' : Kit G (Below G)) : Prop := ∀ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ), v.Bounds Prim.marked B → Law.Calls Prim.draws (B ()) m →
  G.n * G.n + G.n ≤ m → Near (worth c B) (worth c' B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
