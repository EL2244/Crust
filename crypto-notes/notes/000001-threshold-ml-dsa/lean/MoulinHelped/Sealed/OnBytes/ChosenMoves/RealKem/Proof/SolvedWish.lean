import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Plan
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesThin
/-! # The solver answers a party as the plain calls do -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Solve
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinHelped.Threshold
open scoped ENNReal
variable {G : Setup} {α β τ : Type} {K : MoulinHelped.Kem} {named : Bool}

abbrev Priv (G : Setup) : Oracle G ⊕ Own G → Type := Two (Oracle.Ans G) Own.Ans
/-- A table, and a host of the KEM whose decapsulations change nothing. -/
structure At (G : Setup) (τ : Type) where
  g : (z : (Oracle G ⊕ Own G) ⊕ Empty) → Two (Priv G) Nothing z
  h : (x : KemCall G) → τ → Prog Empty Nothing (x.Reply × τ)
  dv : τ → Party G → Bytes → Bytes × Bool
  hd : ∀ t j c, h (.dec j c) t = pure (dv t j c, t)
theorem mapped {q : PMF α} {f : α → β} {r : PMF β} (a : α) (h : q = .pure a) (h' : r = .pure (f a)) : r = q.map f := by rw [h, h', PMF.pure_map]
variable (e : At G τ)
abbrev At.U := Hop.under (Priv G) e.h
def At.o (z : Oracle G) : Oracle.Ans G z := e.g (.inl (.inl z))
def At.o' (i : Party G) (κ : Ring G) : (z : OnBytes.Oracle G) → OnBytes.Oracle.Ans G z
  | .inl z => e.o (.inl (.inl z)) | .inr y => unspot i κ y (e.o (.inl (.inr (spot i κ y))))
def solving (i : Party G) (κ : Ring G) : (z : OnBytes.Oracle G) → Solving G (OnBytes.Oracle.Ans G z)
  | .inl z => oracle (.inl (.inl z)) | .inr y => unspot i κ y <$> oracle (.inl (.inr (spot i κ y)))
def At.w (z : Own G) : z.Ans := e.g (.inl (.inr z))
def ev (p : Solving G α) (t : τ) : PMF (α × τ) := fixed e.g (p.serve e.U t)
def ep (K : MoulinHelped.Kem) (named : Bool) (p : Prims G α) (s : Held G) (t : τ) : PMF (α × Held G × τ) :=
  fixed e.g (p.serve (Law.nest (servingHost K named) e.U) (s, t))
theorem ev_bind (p : Solving G α) (f : α → Solving G β) (t) : ev e (p >>= f) t = (ev e p t).bind fun r => ev e (f r.1) r.2 := by
  rw [ev, Sessions.serve_bind', fixed_bind]; rfl
theorem ev_map (p : Solving G α) (f : α → β) (t) : ev e (f <$> p) t = (ev e p t).map fun r => (f r.1, r.2) := ev_bind e p _ t
theorem ep_bind (p : Prims G α) (f : α → Prims G β) (s t) : ep e K named (p >>= f) s t = (ep e K named p s t).bind fun r => ep e K named (f r.1) r.2.1 r.2.2 := by
  rw [ep, Sessions.serve_bind', fixed_bind]; rfl
theorem ep_map (p : Prims G α) (f : α → β) (s t) : ep e K named (f <$> p) s t = (ep e K named p s t).map fun r => (f r.1, r.2) := ep_bind e p _ s t
theorem ep_prim (x : Prim G) (s t) : ep e K named (prim x) s t = (ev e (servingHost K named x s) t).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [ep, prim, show ∀ u, (Prog.ask x .ret).serve (Law.nest (servingHost K named) e.U) u = Law.nest (servingHost K named) e.U x u from fun u => bind_pure (Law.nest (servingHost K named) e.U x u),
    Law.nest, fixed_map]; rfl
theorem ev_then {p : Solving G α} {a t} (h : ev e p t = .pure (a, t)) (f : α → Solving G β) : ev e (p >>= f) t = ev e (f a) t := by
  rw [ev_bind, h, PMF.pure_bind]
theorem ev_via (q : Prog (Oracle G) (Oracle.Ans G) α) (t) : ev e (q.via oracle) t = (fixed e.o q).map (·, t) := by
  induction q with
  | ret a => exact mapped _ rfl rfl
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem ev_via' (i κ) (q : Prog (OnBytes.Oracle G) (OnBytes.Oracle.Ans G) α) (t) : ev e (q.via (solving i κ)) t = (fixed (e.o' i κ) q).map (·, t) := by
  induction q with
  | ret a => exact mapped _ rfl rfl
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => cases z <;> exact ih _

variable (K) (seed : Party G → Dig) (t : τ)
def sec (j : Party G) (c : Ct) : Short := if j ∈ G.corrupt then decaps K (seed j) c else fun n => (e.dv t j (List.ofFn c)).1.getD n 0
def halfV (a b : Party G) (h : Handle G) : Dig := e.o (.inr (.half (sec K e seed t b (h.from a b)) a b h))
def keyV (named : Bool) (spare : Party G × Party G → Dig) (i j : Party G) : Option (Handle G) → Dig
  | none => if j ∈ G.corrupt then spare (pairOf i j) else e.w (.key none (pairOf i j))
  | some h => if j ∈ G.corrupt then fun k => e.o (.inr (.half h.1.2 i j h.bare)) k ^^^ halfV K e seed t j i h.bare k
    else if named then e.w (.key (some h) (pairOf i j)) else fun k => halfV K e seed t i j h k ^^^ halfV K e seed t j i h k
variable {K seed t}
theorem ev_secret (s : Held G) (j c) : ev e (s.secret K j c) t = .pure (sec K e s.seed t j c, t) := by
  unfold Held.secret secretBy sec; split_ifs
  · rfl
  · show fixed e.g (second (e.h (.dec j _) t) >>= _) = _
    rw [e.hd]; rfl
theorem ev_by (s : Held G) {j} (n : j ∉ G.corrupt) (c) : ev e (secretBy j c) t = .pure (sec K e s.seed t j c, t) := by
  rw [← ev_secret, Held.secret, if_neg n]
theorem ev_both (s : Held G) (i j h) : ev e (s.both K i j h) t = .pure (fun k => halfV K e s.seed t i j h k ^^^ halfV K e s.seed t j i h k, t) := by
  rw [Held.both, ev_then e (ev_secret e s ..)]
  refine (ev_then e (a := halfV K e s.seed t i j h) rfl _).trans ?_
  rw [ev_then e (ev_secret e s ..)]; rfl
theorem ev_key (s : Held G) {i} (hi : i ∉ G.corrupt) (j h) : ev e (s.key named i j h) t = .pure (keyV K e s.seed t named s.spare i j h, t) := by
  rcases h with _ | h
  · rw [Held.key, keyV]; split_ifs <;> rfl
  · rw [Held.key, keyV]; split_ifs with c
    · refine (ev_then e (a := e.o (.inr (.half h.1.2 i j h.bare))) rfl _).trans ?_
      rw [ev_then e (ev_by (K := K) e s hi _)]; rfl
    · rfl
    · rw [ev_then e (ev_by (K := K) e s c _)]
      refine (ev_then e (a := halfV K e s.seed t i j h) rfl _).trans ?_
      rw [ev_then e (ev_by (K := K) e s hi _)]; rfl
theorem ev_keys (s : Held G) {i} (hi : i ∉ G.corrupt) (κ : Ring G) (l : List (Party G)) : ev e (l.mapM fun j => (j, ·) <$> s.key named i j (κ j)) t =
    .pure (l.map fun j => (j, keyV K e s.seed t named s.spare i j (κ j)), t) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, ev_then e (a := (x, keyV K e s.seed t named s.spare i x (κ x))) (by rw [ev_map, ev_key (K := K) e s hi, PMF.pure_map]), ev_then e ih]; rfl
theorem ep_half (s : Held G) (a b h) : ep e K named (prim (.half a b h)) s t = .pure (halfV K e s.seed t a b h, s, t) := by
  rw [ep_prim, servingHost, ev_then e (ev_secret e s ..)]; exact PMF.pure_map ..

/-- The plain calls p give what the program q gives on the oracles, and change nothing. -/
def Sim (K : MoulinHelped.Kem) (named : Bool) (s : Held G) (t : τ) (i : Party G) (κ : Ring G) (p : Prims G α) (q : Prog (OnBytes.Oracle G) (OnBytes.Oracle.Ans G) α) : Prop :=
  ep e K named p s t = (fixed (e.o' i κ) q).map (·, s, t)
variable {e} {s : Held G} {i : Party G} {κ : Ring G}
theorem Sim.bind {p : Prims G α} {q} {f : α → Prims G β} {f'} (h : Sim e K named s t i κ p q) (h' : ∀ a, Sim e K named s t i κ (f a) (f' a)) :
    Sim e K named s t i κ (p >>= f) (q >>= f') := by
  unfold Sim at *
  rw [ep_bind, h, PMF.bind_map, fixed_bind, PMF.map_bind]; exact congrArg _ (funext h')
theorem Sim.ret (a : α) : Sim e K named s t i κ (pure a) (pure a) := mapped _ rfl rfl
theorem Sim.map {p : Prims G α} {q} (f : α → β) (h : Sim e K named s t i κ p q) : Sim e K named s t i κ (f <$> p) (f <$> q) := h.bind fun _ => .ret _
theorem Sim.mapM {A : Type} {f : A → Prims G α} {f'} (l : List A) (h : ∀ x ∈ l, Sim e K named s t i κ (f x) (f' x)) : Sim e K named s t i κ (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .ret _
  | cons x l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h x (.head _)).bind fun _ => (ih fun y m => h y (.tail _ m)).bind fun _ => .ret _
theorem Sim.ask (x : Point G) : Sim e K named s t i κ (unspot i κ x <$> prim (.ask (spot i κ x))) (at' x) := mapped _ rfl rfl
variable {k : Keys G}
/-- The value under the key y. -/
def valueAt (e : At G τ) (y : Dig) (h : Option (Handle G)) (R : Finset (Party G)) : (u : Locked G) → u.Ans
  | .inl (.run rid p) => e.o (.inl (.inr (.keyed y (.run rid (rising h R p))))) | .inl (.echo a b v x) => e.o (.inl (.inr (.keyed y (.echo (marks h R a b) v x))))
  | .inl (.mark l a b v) => e.o (.inl (.inr (.keyed y (.mark l (nums h R a b) v)))) | .inl (.pad v p) => e.o (.inl (.inr (.keyed y (.pad v (marks h R p.1 p.2)))))
variable (hi : i ∉ G.corrupt)
include hi
theorem ep_locking (j h R) (u : Locked G) (w : u.pair = pairOf i j) :
    ep e K named (locking k i j h R u) s t = .pure (valueAt e (keyV K e s.seed t named k.1 i j h) h R u, s, t) := by
  have one (y) : ep e K named (primAt y h R u) s t = .pure (valueAt e y h R u, s, t) := by rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> rfl
  have two (y) : (ev e ((·, s) <$> oracleAt y h R u) t).map (fun r => (r.1.1, r.1.2, r.2)) = .pure (valueAt e y h R u, s, t) := by
    rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> exact PMF.pure_map ..
  unfold locking; split_ifs with c
  · rcases h with _ | h
    · rw [keyV, if_pos c]; exact one _
    · rw [keyV, if_pos c, openKey]
      rw [LawfulMonad.bind_assoc, ep_bind, show ∀ x, ep e K named (prim (.more x)) s t = .pure (e.o (.inr x), s, t) from fun _ => rfl, PMF.pure_bind, LawfulMonad.bind_assoc, ep_bind]
      dsimp only
      rw [ep_half, PMF.pure_bind]
      exact one _
  · rcases h with _ | h
    · rw [keyV, if_neg c, ← w, ep_prim]; exact two _
    · rw [ep_prim, servingHost, keyV, if_neg c]
      cases named
      · rw [if_neg (by simp), if_neg (by simp), ev_then e (ev_both e s ..), w]
        have : (fun n => halfV K e s.seed t (pairOf i j).1 (pairOf i j).2 h n ^^^ halfV K e s.seed t (pairOf i j).2 (pairOf i j).1 h n) =
            fun n => halfV K e s.seed t i j h n ^^^ halfV K e s.seed t j i h n := by
          unfold pairOf
          rcases le_total i j with l | l
          · rw [min_eq_left l, max_eq_right l]
          · rw [min_eq_right l, max_eq_left l]; exact funext fun _ => xor_swap ..
        rw [this]; exact two _
      · rw [if_pos rfl, if_pos rfl, ← w]; exact two _
theorem sim_using (j) (u : Keyed G) (w : duo u = pairOf i j) :
    Sim e K named s t i κ (using' k i j (κ j) κ.new u) (at' (.keyed (keyV K e s.seed t named k.1 i j (κ j)) u)) := by
  refine mapped _ rfl ((ep_locking hi j (κ j) κ.new (.inl u) w).trans ?_)
  obtain rfl := peer_eq w; cases u <;> rfl
theorem sim_want (κ : Ring G) (x : Want G) (keys : Party G → Dig) (n : ¬ (x matches .nonce _ | .seeds ..))
    (q : ∀ j ∈ peers i x, keys j = keyV K e s.seed t named k.1 i j (κ j)) : Sim e K named s t i κ (wantPrim i k κ x) (x.real i keys 0) := by
  have one (j) (m : j ∈ peers i x) (u : Keyed G) (w : duo u = pairOf i j) : Sim e K named s t i κ (using' k i j (κ j) κ.new u) (at' (.keyed (keys j) u)) := by
    rw [q j m]; exact sim_using hi j u w
  cases x with
  | nonce | seeds => exact absurd rfl n
  | ora z => exact mapped _ rfl rfl
  | hash => exact mapped _ rfl rfl
  | pub => exact Sim.ask _
  | runKey j | tag j => exact one j (.head _) _ rfl
  | check j th x y => exact (one j (.head _) (.echo j i th x) (pair_swap ..)).map _
  | expects v j y => exact (one j (.head _) (.mark .view j i v) (pair_swap ..)).map _
  | due v s y => exact (Sim.mapM _ fun j m => one j m (.mark .view j i v) (pair_swap ..)).map _
  | deposit _ v s => exact (Sim.mapM _ fun j m => (one j m (.pad v (pairOf i j)) (duo_pad ..)).map _).map _
  | padded v s | verdict v s => exact ((Sim.mapM _ fun j m => (one j m (.pad v (pairOf i j)) (duo_pad ..)).map _).map _).map _
  | close l v s last m =>
    refine (Sim.mapM _ fun j m => one j m (.mark l i j v) rfl).bind fun give => (Sim.mapM _ fun j m => one j m (.mark l j i v) (pair_swap ..)).bind fun due => ?_
    cases last
    · exact (Sim.ask (.cover ..)).bind fun _ => .ret _
    · exact (Sim.mapM _ fun x _ => Sim.ask (.markHash v x.1 i x.2)).bind fun _ => (Sim.ask (.cover ..)).bind fun _ => .ret _
omit hi in
def spared (k : Keys G) (s : Held G) : Held G := { s with spare := k.1 }
theorem wish_eq (x : Wish G) : ev e (Held.serve named i x (spared k s)) t = (ep e K named (x.prim i k) s t).map fun r => ((r.1, spared k r.2.1), r.2.2) := by
  have old (κ : Ring G) (x : Want G) (n : ¬ (x matches .nonce _ | .seeds ..)) : ev e (((peers i x).mapM fun j => (j, ·) <$> (spared k s).key named i j (κ j)) >>= fun l =>
      (·, spared k s) <$> (x.real i (fun j => (l.lookup j).getD 0) 0).via (solving i κ)) t =
      (ep e K named (wantPrim i k κ x) s t).map fun r => ((r.1, spared k r.2.1), r.2.2) := by
    rw [ev_then e (ev_keys (K := K) e _ hi ..), ev_map, ev_via', sim_want hi κ x (fun j => (((peers i x).map fun j => (j, keyV K e s.seed t named k.1 i j (κ j))).lookup j).getD 0) n fun j m => lookup_pairs m _,
      PMF.map_comp, PMF.map_comp]; rfl
  cases x with
  | old κ x => cases x with
    | nonce | seeds => exact mapped _ rfl rfl
    | _ => exact old κ _ nofun
  | cts | context | cohort => exact mapped _ rfl rfl
  | wide u th => exact mapped _ rfl rfl
  | send u a j =>
    rw [Wish.prim, ep_prim, servingHost, PMF.map_comp, Held.serve, Held.serve]
    show ev e (match s.sent.lookup (i, u, a, j) with | some c => _ | none => _) t = _
    cases s.sent.lookup (i, u, a, j) with
    | some c => exact mapped _ rfl rfl
    | none => dsimp only; rw [ev_map, ev_map, PMF.map_comp]; rfl
  | flow j h rid out R =>
    rw [Held.serve, Wish.prim, ev_then e (ev_key (K := K) e _ hi ..), ep_bind, ep_locking hi j h R (.inl (.run rid (pairOf i j))) rfl, PMF.pure_bind]
    dsimp only
    rw [ep_bind, show ∀ x, ep e K named (prim (.ask x)) s t = .pure (e.o (.inl (.inr x)), s, t) from fun _ => rfl, PMF.pure_bind]
    dsimp only
    rw [ep_bind, ep_locking hi j h R (.inl (.pad rid _)) (by cases out; exacts [pair_swap .., rfl]), PMF.pure_bind]
    exact mapped _ rfl rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Solve
