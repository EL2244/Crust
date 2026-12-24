import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreMore
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ} {g : Fix G}

/-! ## Rules -/
theorem acts_lifts {f : α → Calls G β} (l : List α) (b : Books D) {v σ σ'} (h : rights g (l.mapM f) σ = .pure (v, σ')) :
    acts g (l.mapM fun a => (liftM (f a) : Deed D β)) b σ = .pure ((v, b), σ') := by
  have (l : List α) : (l.mapM fun a => (liftM (f a) : Deed D β)).run b = (·, b) <$> l.mapM f := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, List.mapM_cons, _root_.map_bind]
      show (f a >>= fun y => pure (y, b)) >>= _ = _
      rw [LawfulMonad.bind_assoc]
      refine congrArg _ (funext fun y => ?_)
      rw [pure_bind, _root_.map_bind]
      show (StateT.run (l.mapM fun a => (liftM (f a) : Deed D β)) b >>= fun r => (pure (y :: r.1, r.2) : Calls G _)) = _
      rw [ih, bind_map_left]; rfl
  rw [acts, this]; exact rights_map _ h
theorem mock_want (b : Books D) (x : Want G) (σ) : rights g ((want x).via (b.mock i)) σ = rights g (b.mock i x) σ :=
  congrArg (rights g · σ) (show b.mock i x >>= pure = _ from bind_pure _)
theorem mock_mapM (b : Books D) {f : α → Steps G β} {v : α → β} {σ} (l : List α) (h : ∀ a, rights g ((f a).via (b.mock i)) σ = .pure (v a, σ)) :
    rights g ((l.mapM f).via (b.mock i)) σ = .pure (l.map v, σ) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, Common.via_bind, rights_then _ (h a), Common.via_bind, rights_then _ ih]; rfl
theorem rights_binds {x : Sown G} {z : GameState G} (l : List (Fin 64)) {u : Shelf G} (free : u.Free x) (up' : x.i ∉ u.fallen) :
    rights g (l.mapM fun c => aid (.bindSeed x c)) (z, u) = .pure (l.map fun c => base g (.bindSeed (seeds g x c) x.nonce x.i c),
      z, { u with sown := u.sown ++ l.map fun _ => (x, seeds g x) }) := by
  induction l generalizing u with
  | nil => simp only [List.map_nil, List.append_nil]; rfl
  | cons c l ih =>
    have one : rights g (aid (.bindSeed x c)) (z, u) = .pure (base g (.bindSeed (seeds g x c) x.nonce x.i c), z, { u with sown := u.sown ++ [(x, seeds g x)] }) := by
      show fixed g ((_ <$> up ((Aid.bindSeed x c).under false u)) >>= _) = _
      rw [Aid.under, if_neg (by simpa using ⟨free, up'⟩)]; rfl
    rw [List.mapM_cons, rights_then _ one, rights_then _ (ih (u := { u with sown := u.sown ++ [(x, seeds g x)] }) (fun y m e =>
      (List.mem_append.1 m).elim (free y · e) fun m => by rw [List.mem_singleton.1 m]) up')]
    simp only [List.append_assoc, List.map_cons, List.singleton_append]; rfl
theorem rights_bindKey {rid q} {σ : Under G} (h : σ.2.Listed rid q) : rights g (aid (.bindKey rid q)) σ = .pure (base g (.bindKey (g (.inl (.key rid q))) rid q), σ) := by
  show fixed g ((_ <$> up ((Aid.bindKey rid q).under false σ.2)) >>= _) = _
  rw [Aid.under, if_neg (by simpa using h)]; rfl
/-- The start of a batch makes no test and reads no coin. -/
theorem begin_eq {o κ τ ok l c c'} {t : Task G} :
    let r := Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c {} 0 (.inl (.other (.task t))))
    let r' := Hop.eval (answers o κ (fun _ _ => 0) fun _ _ _ => true) (Sessions.step (V := V) D.level i l c' {} 0 (.inl (.other (.task t))))
    r.1.1 = r'.1.1 ∧ r.2 = r'.2 := by
  have hs (a : Batch G) (q) : (Hop.eval (answers o κ τ ok) (send t false a q)).1.1 = (Hop.eval (answers o κ (fun _ _ => 0) fun _ _ _ => true) (send t false a q)).1.1 ∧
      (Hop.eval (answers o κ τ ok) (send t false a q)).2 = (Hop.eval (answers o κ (fun _ _ => 0) fun _ _ _ => true) (send t false a q)).2 := by
    cases q with
    | send s k => unfold send; dsimp only; split_ifs <;> simp only [eval_bind, eval_pure, and_self]
    | _ => exact ⟨rfl, rfl⟩
  show (Hop.eval _ (Sessions.begin t i l {})).1.1 = (Hop.eval _ (Sessions.begin t i l {})).1.1 ∧ (Hop.eval _ (Sessions.begin t i l {})).2 = (Hop.eval _ (Sessions.begin t i l {})).2
  unfold Sessions.begin
  split_ifs
  swap; · exact ⟨rfl, rfl⟩
  simp only [eval_bind, eval_each, eval_call, eval_pure, answers]
  exact ⟨(hs _ _).1, congrArg (fun y => ({ batch := some y } : Memory G)) (hs _ _).2⟩
theorem share_kept {recs : Shares G} {z : GameState G} (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1)) {t : Task G}
    (ad : Admits i (mine recs i) t) : (z.2.share t i).isSome := by
  obtain ⟨-, bt, mi, sh⟩ := ad
  obtain ⟨keep, rfl⟩ := keep
  rw [share_mine] at sh
  cases t with
  | batch S key K =>
    simp only [share, State.share, mi, if_true, Option.isSome_map, List.find?_isSome] at sh ⊢
    obtain ⟨y, my, e⟩ := sh
    exact ⟨y, (List.mem_filter.1 (List.mem_filter.1 my).1).1, e⟩
  | _ => cases bt
theorem Admits.batched {l} {t : Task G} (ad : Admits i l t) : Batched t := by
  cases t with
  | batch S key K => exact ⟨_, _, _, rfl⟩
  | _ => cases ad.2.1

/-! ## The three parts of dealing -/
def binding (i : Party G) (a : Proc G) (b : Books D) : Deed D (Word G) := do
  let y := ((← get).dealt.lookup (a.rid, i)).getD {}
  let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
  let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do aid (.ask (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
    else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
  pure (.deal y u v)
def replying (i : Party G) (a : Proc G) : Deed D (Word G) := do
  let b ← get; let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
  match b.dealt.lookup (a.rid, i), root i with
  | none, .inl no => do
    let named ← (each G.n fun j => if j ∈ G.corrupt then do
      let k ← b.runKey i j a.rid; pure (some (← aid (.ask (.streams k i j)), ← aid (.ask (.streams k j i)))) else pure none : Calls G _)
    let y ← move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
    modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders ∧ t.attempts ≠ 0, none, false, none⟩) :: b.base }
    binding i a b
  | _, _ => binding i a b
theorem dealing_eq (a : Proc G) : (dealing i a : Deed D _) = get >>= fun b => if (b.roots.lookup a.rid).isNone then
    (liftM (aid (.list a.rid a.t.parties) : Calls G Unit) : Deed D Unit) >>= fun _ => ((honest a.t.parties).mapM fun j => (liftM (do
      let c ← move .look; let _ ← move (.start j a.t); let c' ← move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G (Party G × (ℕ ⊕ ℕ))) : Deed D _)) >>= fun l =>
    (modify fun b => { b with roots := (a.rid, a.t, fun j => (l.lookup j).getD (.inr 0)) :: b.roots }) >>= fun _ => replying i a
    else replying i a := rfl
variable {K : Keys G} {b₀ b : Books D} {F : List (Party G)} {z : GameState G} {u : Shelf G} (hi : i ∉ G.corrupt) (fl : ∀ j, j ∈ F ↔ j ∈ G.corrupt) (st : Stocked g F u)
include hi fl st
theorem rights_openKey {j rid} (hj : j ∈ G.corrupt) : rights g (b₀.runKey i j rid) (z, u) = .pure (runKey g K i j rid, z, u) := by
  rw [Books.runKey, if_pos (.inr hj)]; exact rights_open st min_le_max (opened_pair.2 (.inr ((fl j).2 hj)))
theorem acts_binding (a : Proc G) (free : u.Free (a.sown i)) (mi : i ∈ a.t.parties) (ls : Lists u a.t a.rid) : acts g (binding i a b₀) b (z, u) =
    .pure ((.deal ((b.dealt.lookup (a.rid, i)).getD {}) ((places a.t i).map fun c => base g (.bindSeed (seeds g (a.sown i) c) a.nonce i c))
      ((partners a.t i).map fun j => base g (.bindKey (runKey g K i j a.rid) a.rid (pairOf i j))), b),
      z, { u with sown := u.sown ++ (places a.t i).map fun _ => (a.sown i, seeds g (a.sown i)) }) := by
  have st' : Stocked g F { u with sown := u.sown ++ (places a.t i).map fun _ => (a.sown i, seeds g (a.sown i)) } := ⟨st.1, st.2, st.3⟩
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lifts _ _ (rights_binds _ free fun c => hi ((fl i).1 (st.fallen ▸ c))))).trans
    ((acts_then _ (acts_mapM _ _ fun j mj => ?_)).trans (acts_pure ..)))
  split_ifs with c
  · exact (rights_then _ (rights_openKey hi fl st' c)).trans (rights_ask ..)
  · exact rights_bindKey (listed_pair (t := a.t) ls (mem_sdiff.2 ⟨mi, hi⟩) (mem_sdiff.2 ⟨(mem_others.1 (List.mem_filter.1 mj).1).1, c⟩))
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
