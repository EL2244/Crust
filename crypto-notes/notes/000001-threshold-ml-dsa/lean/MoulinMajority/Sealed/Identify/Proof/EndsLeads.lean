import MoulinMajority.Sealed.Identify.Ends
import MoulinMajority.Sealed.Identify.Proof.SureLateAkin
import MoulinMajority.Proof.Simulation.TruthAlg
/-! # Lists that fit and hold the honest entries give the true values -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
open Shared.Gauss MoulinMajority.Check
variable {γ : Type} {g : Oracles} {u : Task G} {o : Party G → OutputShares} {i : Party G} {E : Option β → List Vals → Prop}
/-- If the lists hold the entries of the honest steps q and pass the tests, the steps of party i end as E says. -/
def Leads (g : Oracles) (u : Task G) (i : Party G) (o : Party G → OutputShares) :
    (Option β → List Vals → Prop) → PostCommit G β → (Party G → PostCommit G γ) → Prop
  | E, .ask x k, q => Leads g u i o E (k (x.at g)) q
  | E, .send s k, q => ∃ (s' : Party G → Outgoing G OutputShares) (k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G γ),
      (∀ j ∈ u.parties \ G.corrupt, (q j).run g = .send (s' j) (k' j)) ∧
      ∀ b : Party G → Message G, (∀ j ∈ u.parties \ G.corrupt, (b j).toCoordinator = ((s' j).body (o j)).toCoordinator ∧ (b j).entry = ((s' j).body (o j)).entry) →
        ∀ f, tested u s b = some f → (s.echo = ∅ → E none [f 0]) ∧ (s.echo ≠ ∅ → ∀ r l (r' : Party G → Broadcast G) (l' : Party G → Party G → Vals),
          (s.lists → (∀ e ∈ u.parties, l e = hub u s b i e) ∧ ∀ j ∈ u.parties \ G.corrupt, ∀ e ∈ u.parties, l' j e = hub u s b j e) →
          Leads g u i o (fun b y => E b (f 0 :: y)) (k r l) fun j => k' j (r' j) (l' j))
  | E, .done b, _ => E (some b) []
  | E, .fail, _ => E none []
theorem Leads.map {δ : Type} (ψ : γ → δ) {p : PostCommit G β} {q : Party G → PostCommit G γ} (h : Leads g u i o E p q) : Leads g u i o E p fun j => ψ <$> q j := by
  induction p generalizing q E with
  | ask x k ih => exact ih _ h
  | fail => exact h
  | done b => exact h
  | send s k ih =>
    obtain ⟨s', k', h2, h3⟩ := h
    exact ⟨s', fun j r l => ψ <$> k' j r l, fun j hj => by rw [run_map_late, h2 j hj]; rfl, fun b hb f e =>
      ⟨(h3 b hb f e).1, fun e' r l r' l' a => ih _ _ ((h3 b hb f e).2 e' r l r' l' a)⟩⟩
theorem Leads.mono {E' : Option β → List Vals → Prop} {p : PostCommit G β} {q : Party G → PostCommit G γ} (h : Leads g u i o E p q) (e : ∀ b l, E b l → E' b l) :
    Leads g u i o E' p q := by
  induction p generalizing q E E' with
  | ask x k ih => exact ih _ h e
  | fail => exact e _ _ h
  | done b => exact e _ _ h
  | send s k ih =>
    obtain ⟨s', k', h2, h3⟩ := h
    exact ⟨s', k', h2, fun b hb f a => ⟨fun c => e _ _ ((h3 b hb f a).1 c), fun e' r l r' l' c => ih _ _ ((h3 b hb f a).2 e' r l r' l' c) fun _ _ => e _ _⟩⟩
theorem Leads.congr {p : PostCommit G β} {q q' : Party G → PostCommit G γ} (h : Leads g u i o E p q)
    (e : ∀ j ∈ u.parties \ G.corrupt, (q' j).run g = (q j).run g) : Leads g u i o E p q' := by
  induction p with
  | ask y k ih => exact ih _ h
  | fail => exact h
  | done b => exact h
  | send s k _ =>
    obtain ⟨s', k', h2, h3⟩ := h
    exact ⟨s', k', fun j hj => (e j hj).trans (h2 j hj), h3⟩
theorem Leads.ask {x : Ask} {k : x.Ans → PostCommit G β} {k' : Party G → x.Ans → PostCommit G γ}
    (h : Leads g u i o E (k (x.at g)) fun j => k' j (x.at g)) : Leads g u i o E (.ask x k) fun j => .ask x (k' j) :=
  Leads.congr (p := k (x.at g)) h fun _ _ => rfl
theorem Leads.require {p : Prop} {k : Unit → PostCommit G β} {k' : Party G → Unit → PostCommit G γ}
    (h : p → Leads g u i o E (k ()) (k' · ())) (h' : ¬ p → E none []) : Leads g u i o E (MoulinMajority.require p >>= k) fun j => MoulinMajority.require p >>= k' j := by
  simp only [st_require_bind]
  split_ifs with c
  exacts [h c, h' c]
variable (hG : G.Ok) (ok : u.Ok) (hi : i ∈ u.parties)
include ok hi in
theorem leads_list {x₀ : OutputShares → Vals} {x : Party G → OutputShares → Vals} {step} {k : (ℕ → Vals) → PostCommit G β} {k' : Party G → (ℕ → Vals) → PostCommit G γ}
    (h : ∀ l c, fit G.point u.parties u.f l = some c → (∀ j ∈ u.parties \ G.corrupt, l j = x j (o j)) → Leads g u i o (fun b y => E b (c 0 :: y)) (k c) (k' · c)) :
    Leads g u i o E (.send (listFlight u i x₀ step) fun _ l => (fit G.point u.parties u.f l).elim .fail k)
      fun j => .send (listFlight u j (x j) step) fun _ l => (fit G.point u.parties u.f l).elim .fail (k' j) := by
  have li : (listFlight u i x₀ step).lists = true := decide_eq_true hi
  have ne : (listFlight u i x₀ step).echo ≠ ∅ := ok.2.1.ne_empty
  refine ⟨_, _, fun j hj => rfl, fun b hb f hf => ⟨fun e => absurd e ne, fun _ r l r' l' a => ?_⟩⟩
  obtain ⟨a, a'⟩ := a li
  rw [tested, if_pos (.inl li)] at hf
  have sh (j e) : hub u (listFlight u i x₀ step) b j e = shownAt (listFlight u i x₀ step) b e := by simp [hub, shownAt, listFlight, ok.2.1.ne_empty]
  have fl : fit G.point u.parties u.f l = some f := (fit_agrees fun e he => (a e he).trans (sh i e)).trans hf
  have fj (j) (hj : j ∈ u.parties \ G.corrupt) : fit G.point u.parties u.f (l' j) = some f := (fit_agrees fun e he => (a' j hj e he).trans (sh j e)).trans hf
  refine Leads.congr (q := fun j => k' j f) ?_ fun j hj => by rw [fj j hj]; rfl
  show Leads g u i o _ ((fit G.point u.parties u.f l).elim .fail k) _
  rw [fl]
  exact h _ f hf fun j hj => by simp [shownAt, listFlight, ok.2.1.ne_empty, (hb j hj).2, (mem_sdiff.1 hj).1]
include hG ok hi in
theorem leads_opened {x step} {k : Vals → PostCommit G β} {k' : Party G → Vals → PostCommit G γ} (hx : Lin x)
    (h : Leads g u i o (fun b y => E b (x (secretOf u.parties u.f o) :: y)) (k (x (secretOf u.parties u.f o))) (k' · (x (secretOf u.parties u.f o)))) :
    Leads g u i o E (openChecked u i x step >>= k) fun j => openChecked u j x step >>= k' j := by
  simp only [opened_bind]
  exact leads_list ok hi fun l c hc e => by rw [fit_total hG ok hc hx e]; exact h
include hG ok hi in
theorem leads_spread {n x step} {k : Vals × Vals → PostCommit G β} {k' : Party G → Vals × Vals → PostCommit G γ} (hx : Lin x)
    (h : let v := cut n (x (secretOf u.parties u.f o)); ∀ y, Leads g u i o (fun b l => E b (v :: codeword u.f v 0 :: l)) (k (v, y)) (k' · (v, y))) :
    Leads g u i o E (openBatched u i n x 0 step >>= k) fun j => openBatched u j n x 0 step >>= k' j := by
  simp only [spread_bind]
  refine ⟨_, _, fun j _ => rfl, fun b hb F hF => ⟨fun e => absurd e ok.2.1.ne_empty, fun _ r l r' l' a => ?_⟩⟩
  have e₀ (j) (hj : j ∈ u.parties \ G.corrupt) : shownAt (spreadFlight u n x step) b j = cut n (x (o j)) := by rw [shownAt, if_pos (.inl rfl), (hb j hj).1]; rfl
  rw [tested, if_pos (.inl rfl)] at hF
  have inj := old_injOn hG ok
  have top (a) (_ : a ∈ u.parties) : G.point a ≤ 128 := (point_le hG a).2
  have many := honest_more hG ok
  have F0 : F 0 = cut n (x (secretOf u.parties u.f o)) := fit_total hG ok hF (hx.cut n) e₀
  have own (j : Party G) : ∃ c, fit G.point u.parties u.f (fun i => codeword u.f (b i).toCoordinator (G.point j)) = some c ∧
      c 0 = codeword u.f (F 0) (G.point j) := by
    have at' (i) (hi : i ∈ u.parties) : codeword u.f (b i).toCoordinator (G.point j) =
        curve u.f (fun m => codeword u.f (F m) (G.point j)) (G.point i) :=
      (congrArg (codeword u.f · _) (fit_spec hF i hi)).trans (map_curve (symbolsL _ _) ..)
    obtain ⟨c, hc⟩ := fit_of_curve at'
    exact ⟨c, hc, fit_unique inj top (many.trans (card_le_card sdiff_subset)) hc at' 0 (Nat.zero_le _)⟩
  choose c hc c0 using own
  obtain ⟨a, a'⟩ := a rfl
  have fi : fit G.point u.parties u.f l = some (c i) := (fit_agrees a).trans (hc i)
  have fj (j) (hj : j ∈ u.parties \ G.corrupt) : fit G.point u.parties u.f (l' j) = some (c j) := (fit_agrees (a' j hj)).trans (hc j)
  dsimp only
  rw [fi]
  refine Leads.congr (leads_list (x := fun j _ => cat (ceilDiv n.1 (u.f + 1), ceilDiv n.2 (u.f + 1)) (c j 0) 0) ok hi fun l₂ c₂ h₂ e₂ => ?_) fun j hj => by rw [fj j hj]; rfl
  have := (spread_list inj top h₂ sdiff_subset many n (F 0) 0 fun j hj => by rw [e₂ j hj, c0]; simp [curve]).1
  rw [F0, cut_twice] at this
  have sym : c₂ 0 = codeword u.f (F 0) 0 := (fit_agree inj top h₂ sdiff_subset many (c' := groups u.f (F 0)) (fun j hj => by
    rw [e₂ j hj, c0, F0, symbols_short, symbols_eq]) 0 (Nat.zero_le _)).trans (up_curve_zero ..).symm
  rw [show (cut n fun e => c₂ (e % (u.f + 1)) (e / (u.f + 1))) = _ from this, sym, F0]
  exact h _
include hG ok in
theorem leads_told {x : OutputShares → Vals} (hx : Lin x) (h : E none [x (secretOf u.parties u.f o)]) :
    Leads g u i o E (.send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail)
      fun _ => (.send { body := fun o => { toCoordinator := x o } } fun _ _ => .fail : PostCommit G γ) := by
  refine ⟨_, _, fun j _ => rfl, fun b hb f hf => ⟨fun _ => ?_, fun e => absurd rfl e⟩⟩
  rw [tested, if_pos (.inr rfl)] at hf
  rw [fit_total hG ok hf hx fun j hj => by rw [shownAt, if_pos (.inr rfl), (hb j hj).1]]
  exact h
include hG ok hi
theorem leads_load (key word told) : Leads g u i o (fun b _ => b = some ⟨key, g (.a key.rho), masked (secretOf u.parties u.f o),
      fun τ => (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image (g (.a key.rho)) (rounded u x 0) k⟩)
    (openMaskedKey u i key word told) fun j => some <$> openMaskedKey u j key word told :=
  Leads.map _ (leads_spread hG ok hi ((Lin.name .key).sub (.name .keyMask)) fun _ => Leads.ask rfl)
omit hG ok hi in
/-- The last lists of a phase on the values x, from the picks. -/
def endOf (u : Task G) (ts : List ℕ) (x : OutputShares) (pk : ℕ → Option Moulin.Proof.Pick) : List Vals :=
  let c (τ : ℕ) : Option Chal := (pk τ).map (·.c); let live := ts.filter (c · ≠ none)
  let v := gvPoints u (masked x) c live x
  let accept := ofP (byAttempt live 1 fun τ _ => ∑ j ∈ range 120 with Admitted u.row (v (live.idxOf τ)).1 j, (x (.noise τ) (1 + j)).1)
  let taken := live.filter fun τ => (accept (live.idxOf τ)).1 = 1
  if live = [] then [] else [v, accept] ++ if taken = [] then [] else [ofQ (byAttempt taken 1280 fun τ => nth (signZ c x τ))]
omit hG ok hi in
theorem byAttempt_congr {W : Type} [Zero W] {l : List ℕ} {n : ℕ} {f f' : ℕ → ℕ → W} (e : ∀ τ ∈ l, f τ = f' τ) : byAttempt l n f = byAttempt l n f' := funext fun k => by
  unfold byAttempt
  rcases h : l[k / n]? with _ | τ
  · rfl
  · exact congrFun (e τ (List.mem_of_getElem? h)) _
theorem leads_tail (ts : List ℕ) (pk : ℕ → Option Moulin.Proof.Pick) : let x := secretOf u.parties u.f o
    let c (τ : ℕ) : Option Chal := (pk τ).map (·.c); let live := ts.filter (c · ≠ none)
    Leads g u i o (fun _ y => y = endOf u ts x pk)
      (require (live ≠ []) >>= fun _ => openChecked u i (gvPoints u (masked x) c live) (.testValue c) >>= signAcc u i c live)
      fun j => require (live ≠ []) >>= fun _ => openChecked u j (gvPoints u (masked x) c live) (.testValue c) >>= signAcc u j c live := by
  intro x c live
  let v := gvPoints u (masked x) c live x
  let acc := accPoints u live (gvOf live v) x
  let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
  have ea : acc = ofP (byAttempt live 1 fun τ _ => ∑ j ∈ range 120 with Admitted u.row (v (live.idxOf τ)).1 j, (x (.noise τ) (1 + j)).1) :=
    congrArg ofP (byAttempt_congr fun τ mem => by rw [gvOf, (idxOf?_get mem).1, Option.map_some, Option.getD_some])
  have val : endOf u ts x pk = if live = [] then [] else [v, acc] ++ if taken = [] then [] else [ofQ (byAttempt taken 1280 fun τ => nth (signZ c x τ))] := by
    unfold taken; rw [ea, endOf]
  refine Leads.require (fun ne => leads_opened hG ok hi (lin_gvPoints ..) (leads_opened hG ok hi (lin_accPoints ..)
    (Leads.require (p := taken ≠ []) (fun n => leads_told hG ok (lin_signZs c _) ?_) fun n => ?_))) fun n => ?_
  · rw [val, if_neg ne, if_neg n]; rfl
  · rw [val, if_neg ne, if_pos (not_not.1 n)]; rfl
  · rw [val, if_pos (not_not.1 n)]
omit hG ok hi in
theorem tildes_eq (p : ReadyBatch) (ts : List ℕ) (w : Vals) : tildes p ts w = fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + (p.image τ).getD 0 k :=
  funext fun τ => by
    unfold tildes
    by_cases mem : τ ∈ ts
    · rw [ReadyBatch.on, if_pos mem]
    · rw [List.idxOf?_eq_none_iff.2 mem, Option.map_none, Option.map_none]
omit hG ok hi in
theorem eval_trueLists (p : ReadyBatch) (ts msg) (x : OutputShares) (hA : p.A = g (.a p.key.rho)) : let w := cut (0, 1536 * ts.length) (signW p.A ts x)
    eval g (trueLists u p ts msg x) = [0, w, codeword u.f w 0] ++ endOf u ts x ((Ask.offsets u.row p.A ((Ask.spend p.key p.A msg).at g) (tildes p ts w)).at g) := by
  have ea (y : Ask) : eval g (answered y) = y.at g := by cases y <;> rfl
  intro w
  rw [tildes_eq, trueLists, eval_bind, Hop.eval_call, ← hA, eval_bind, ea]
  dsimp only
  rw [eval_bind, ea, eval_pure]
  show _ ++ _ = _ ++ endOf u ts x _
  refine congrArg _ ?_
  change _ = endOf u ts x (Ask.at g (.offsets u.row p.A _ fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k =>
    (cut (0, 1536 * ts.length) (ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (x (.nonce τ) k).2))) (1536 * n + k)).2 + (p.image τ).getD 0 k))
  generalize Ask.at g (.offsets ..) = pk
  rfl
theorem leads_sign (p : ReadyBatch) (ts msg) (hA : p.A = g (.a p.key.rho)) (hd : p.maskedKey = masked (secretOf u.parties u.f o)) :
    Leads g u i o (fun _ y => y = eval g (trueLists u p ts msg (secretOf u.parties u.f o))) (signing u i p ts msg)
      fun j => (fun _ => (none : Option ReadyBatch)) <$> signing u j p ts msg := by
  rw [eval_trueLists p ts msg _ hA]
  refine Leads.map _ ?_
  simp only [signing_eq]
  refine Leads.ask ⟨_, _, fun j _ => rfl, fun b hb f hf => ⟨fun e => absurd e ok.2.1.ne_empty, fun _ _ _ _ _ _ => ?_⟩⟩
  rw [tested, if_neg (by simp [ok.2.1.ne_empty])] at hf
  cases hf
  refine leads_spread hG ok hi (lin_signW p.A ts) fun y => ?_
  have e (j : Party G) (mu z) : signGv u j p ts mu z = .ask (.offsets u.row p.A mu (tildes p ts z.1)) fun pick =>
      let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
      require (live ≠ []) >>= fun _ => openChecked u j (gvPoints u p.maskedKey c live) (.testValue c) >>= signAcc u j c live := rfl
  simp only [e, hd]
  exact Leads.ask ((leads_tail hG ok hi ts _).mono fun _ _ a => by rw [a]; rfl)
end MoulinMajority.Sealed.Identify.Sure
