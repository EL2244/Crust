import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.Blame.Apart
import RobustTables.Proof.Blame.Account

/-! # Accounts and disputes in both runs: tools -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Blame (Pair' Twin Twins coupled_supp mem_path)
open RobustTables.Blame.Parting (plays_of)
namespace Parting
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {Z : J.Cheats C} {b : Keys J.Y} {u u' u'' : Sim J C} {ε : ℝ}

/-- Functions for the game with accounts alone, with the same values below. -/
def down (g : Fns J C) : Sworn.Fns J.Y C
  | .inl z => low g z
  | .inr z => (Ledger.Extra.law z).support_nonempty.some
theorem onMove_down : onMove U Q key g = Blame.onMove U.1 Q key (down g) := rfl
theorem grows_refl (u : Sim J C) : Grows u u :=
  ⟨le_rfl, ⟨fun _ => id, subset_rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id, fun _ => subset_rfl,
    fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩, fun _ _ => id, List.Subset.refl _, fun _ _ => id, fun _ _ => id, rfl, List.Subset.refl _, subset_rfl, fun _ => id,
    fun _ _ _ _ => id, fun _ => id, fun _ _ => id, fun _ _ => id⟩
theorem grows_trans (h : Grows u u') (h' : Grows u' u'') : Grows u u'' :=
  ⟨h.count.trans h'.count, Sound.Unluck.later_trans h.later h'.later, fun j c e => h'.told j c (h.told j c e), List.Subset.trans h.note h'.note,
    fun z a e => h'.table z a (h.table z a e), fun z a e => h'.vals z a (h.vals z a e), h'.key.trans h.key, List.Subset.trans h.signed h'.signed, h.shown.trans h'.shown,
    fun k e => h'.fixed k (h.fixed k e), fun j s l v e => h'.said j s l v (h.said j s l v e), fun k e => h'.known k (h.known k e), fun n o e => h'.offers n o (h.offers n o e),
    fun z a e => h'.trail z a (h.trail z a e)⟩
theorem passes_grow (h : Grows u u') {j m σ} (e : Blame.Passes u.book j m σ) : Blame.Passes u'.book j m σ :=
  ⟨h.key ▸ e.1, e.2.imp (fun x => h.shown x) fun x => h.signed x⟩
theorem offers_grow (up : Upheld U w key g u) (up' : Upheld U w key g u') (h : Grows u u') {n} (e : u.board.offers n ≠ none) : u'.board.offers n ≠ none := by
  have a : u.board.offers n = (u.track.offers n).map (·.1) := congrFun up.tracks.2.2 n
  have a' : u'.board.offers n = (u'.track.offers n).map (·.1) := congrFun up'.tracks.2.2 n
  rcases o : u.track.offers n with _ | o'
  · rw [a, o] at e; exact (e rfl).elim
  · rw [a', h.offers n o' o]; nofun
theorem opened_calm {s t : X.State} (h : Calm s t) : opened t = opened s := by
  obtain ⟨T, h⟩ := h
  have e := congrArg (fun x : X.State => opened x) h
  exact e
theorem near_mono {D D' : ℤ} {v : Ideal X} (h : Near D u v) (e : D ≤ D') : Near D' u v := ⟨h.state, h.hash, h.tries, h.others.trans (by omega)⟩
theorem weaken {l : Option (Listing p)} {k k' : ℕ} {σ τ} (h : Tied U w key g Z b l k σ τ) (e : k' ≤ k) : Tied U w key g Z b l k' σ τ :=
  ⟨h.inv, h.ready, near_mono h.near (by omega), h.own, h.held, h.front, h.named, h.off, h.begun, h.laid⟩
theorem order_stays (h : ∀ x (u : Sim J C) r u', Step U w Q key g x u r u' → u.Bad → u'.Bad) (x) (σ : Left' Z) (e : σ.2.Bad) :
    ∀ r ∈ (simOrder U w Q key Z g x σ).support, r.2.2.Bad := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_inv (Inv := Sim.Bad) (fun x u e r hr => h x u r.1 r.2 hr e) _ e y hy
variable (b) in
/-- The two runs as a pair of hosts for orders. -/
def orderPair (h : ∀ x (u : Sim J C) r u', Step U w Q key g x u r u' → u.Bad → u'.Bad) :
    Pair' (Two (fun _ : Bytes => Out) (Order.Reply (X := X))) (Left' Z) (Right' U w g Z b) :=
  ⟨simOrder U w Q key Z g, idealOrder U w Q key Z g b, fun σ => σ.2.Bad, order_stays h⟩
theorem alike_iff (h : ∀ x (u : Sim J C) r u', Step U w Q key g x u r u' → u.Bad → u'.Bad) {α : Type} {pre} {c : X.Office α} {post} :
    Alike U w Q key g Z b pre c post ↔ Twin (orderPair b h) pre c post := .rfl
/-- The fields of the record that these orders leave. -/
def Same {σ : Type} (N N' : J.Net σ) : Prop := N'.front = N.front ∧ N'.fixed = N.fixed ∧ N'.begun = N.begun ∧ N'.stalled = N.stalled
/-- The relation after an order. -/
theorem tied_next {l} {k k' : ℕ} {σ τ} (h : Tied U w key g Z b l k σ τ) {N : J.Net Z.σ} {N' v D} (up : Upheld U w key g u) (grows : Grows σ.2 u) (front : u.front = σ.2.front)
    (near : Near D u v) (le : D ≤ 2 * u.count.2.2 - k') (own : Own U w g Z b N') (held : N'.own = (N, heldOf u, opened u.state)) (e : Same σ.1 N) (off : N.off ⊆ C) :
    Tied U w key g Z b l k' (N, u) (N', v) where
  inv := up
  ready := ⟨let ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.ready.key; (grows.later.key x hx).trans_ne nofun, front ▸ h.ready.named,
    fun j hj => grows.shown (h.ready.shown j hj)⟩
  near := near_mono near le
  own := own
  held := held
  front := e.1.trans (h.front.trans front.symm)
  named := fun y hy => e.2.1 ▸ h.named y (front ▸ hy)
  off := ⟨off, e.2.2.2 ▸ h.off.2⟩
  begun := fun n hn => offers_grow h.inv up grows (h.begun n (e.2.2.1 ▸ hn))
  laid := fun x hx => Blame.Accounts.laid_later grows.later (h.laid x hx)
theorem filed_of {l k σ τ} (h : Tied U w key g Z b l k σ τ) : Filed σ.1 σ.2 := ⟨h.front, h.named, h.begun, h.off.1⟩
/-- The part of the network under a word, in both runs. -/
theorem tell_twin (inside : Inside) (fine : X.Fine C U.1 ε) (ok : J.Ok C) (x : X.Word) (hx : ∀ v, heard v x = v) {N : J.Net Z.σ} {N' : X.Net (cheats U w Z (extras g) b).σ}
    {v : Ideal X} {D} {post} (held : N'.own = (N, heldOf u, opened u.state)) (fixed : N'.fixed = N.fixed) (filed : Filed N u)
    (up : Upheld U w key g u) (near : Near D u v) (safe : Safely (Fitting N.fixed N.begun u.state u.front (Blame.toldBy x)) post (clerk Z x N)) :
    Coupled (fun r r' => r.2.Bad ∨ r'.1.1 = r.1.1 ∧ r'.1.2.own = (r.1.2, heldOf r.2, opened r.2.state) ∧ Upheld U w key g r.2 ∧ Near D r.2 r'.2 ∧ Grows u r.2 ∧
        r.2.front = u.front ∧ Acts U w Q key g (clerk Z x N) u r.1 r.2 ∧ r'.2.2.2.1 = v.2.2.1 ∧ post r.1 ∧ Calm u.state r.2.state) 1 0
      (lawWith (onDeed U w Q key g) (clerk Z x N) u) (lawWith (onMove U Q key g) (Firm.tell (cheats U w Z (extras g) b) x N') v) := by
  have a := inside p X J C U w Q ε key g fine ok _ (clerk Z x N) _ N.fixed N.begun u.state (Blame.toldBy x) D u N'.asked v safe up near (Blame.Calm.refl _)
    filed.named filed.begun
  have c : Coupled (fun r r' => r.2.Bad ∨ r'.1.1 = r.1.1 ∧ r'.1.2.own = (r.1.2, heldOf r.2, opened r.2.state) ∧ Upheld U w key g r.2 ∧ Near D r.2 r'.2 ∧ Grows u r.2 ∧
        r.2.front = u.front ∧ post r.1 ∧ Calm u.state r.2.state) 1 0
      (lawWith (onDeed U w Q key g) (clerk Z x N) u) (lawWith (onMove U Q key g) (Firm.tell (cheats U w Z (extras g) b) x N') v) := by
    rw [Firm.tell, lawWith_map, lawWith_serve, PMF.map_comp, fixed]
    show Coupled _ 1 0 _ (PMF.map _ (lawWith (onPeep U Q key g N.fixed)
      (_ <$> within U w (extras g) N'.own.1.front N'.own.2.2 (Blame.toldBy x) (clerk Z x N'.own.1) N'.own.2.1) (N'.asked, v)))
    rw [held, lawWith_map, PMF.map_comp, ← PMF.map_id (lawWith (onDeed U w Q key g) (clerk Z x N) u)]
    dsimp only
    rw [filed.front]
    refine Coupled.map (a.mono (fun r r' e => e.imp_right fun e => ?_) le_rfl le_rfl)
    obtain ⟨e₁, e₀, e₂, e₃, e₄, e₅, e₇, e₆⟩ := e
    exact ⟨congrArg Prod.fst e₁.symm, Prod.ext (congrArg Prod.snd e₁.symm) (Prod.ext e₂.symm ((hx _).trans (opened_calm e₇).symm)), e₃, e₄, e₅, e₆, e₀, e₇⟩
  refine (coupled_supp c).mono (fun r r' e => e.1.imp_right fun y =>
    ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1, mem_path.1 e.2.1, ?_, y.2.2.2.2.2.2⟩) le_rfl le_rfl
  exact (tell_quiet (plays_of (g := down g) e.2.2)).held
/-- An order, from the code of both networks. -/
theorem alike_order (owns : ∀ x τ, Own U w g Z b τ.1 → ∀ r ∈ (idealOrder U w Q key Z g b x τ).support, Own U w g Z b r.2.1) {x : X.Order}
    {I : Left' Z → Right' U w g Z b → Prop} {K : x.Reply → Left' Z → Right' U w g Z b → Prop} (own : ∀ σ τ, I σ τ → Own U w g Z b τ.1)
    (h : ∀ σ τ, I σ τ → Coupled (fun r r' => r.2.Bad ∨ r.1.1 = r'.1.1 ∧ (Own U w g Z b r'.1.2 → K r.1.1 (r.1.2, r.2) (r'.1.2, r'.2))) 1 0
      (lawWith (onDeed U w Q key g) (Knit.network Z (.inr x) σ.1) σ.2) (lawWith (onMove U Q key g) (Firm.network C (cheats U w Z (extras g) b) (.inr x) τ.1) τ.2)) :
    Alike U w Q key g Z b I (order x) K := fun σ τ i => by
  rw [order, lawWith_call, lawWith_call]
  have c : Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ (Own U w g Z b r'.2.1 → K r.1 r.2 r'.2)) 1 0 (simOrder U w Q key Z g (.inr x) σ)
      (idealOrder U w Q key Z g b (.inr x) τ) := Coupled.map (h σ τ i)
  exact (coupled_supp c).mono (fun r r' e => e.1.imp_right fun y => ⟨y.1, y.2 (owns _ τ (own σ τ i) r' e.2.2)⟩) le_rfl le_rfl
end Parting

end RobustTables.Passes.Onward
