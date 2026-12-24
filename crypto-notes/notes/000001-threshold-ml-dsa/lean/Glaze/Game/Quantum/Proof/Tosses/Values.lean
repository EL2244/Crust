import Glaze.Game.Quantum.Proof.Tosses.ValuesSim
import Glaze.Game.Quantum.Proof.Sessions.HopsSeeds
/-! # Values at totals: a total stays hidden until its step settles -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Valued
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks (Lock good won layer through bounds_layer averages_won averages_kept' half half_off half_some half_none Embeds val_rest
  Lately late_box won_ne_top)
open Common.Hop.Moment (rest chance_box)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {P : Plan}

abbrev Ask (P : Plan) := Keyed.Call (H := P.S) (X := P.S) P.M Eq
abbrev Told : Ask P → Type := Keyed.Call.Reply (fun _ => P.V) Eq
abbrev Cel (P : Plan) := Keyed.Cell P.M P.S P.S
abbrev Held : Cel P → Type := Keyed.Cell.Ans fun _ => P.V
abbrev Wide : Bundle P ⊕ Cel P → Type := Two (Bundle.Ans P) Held
abbrev wideLaw (P : Plan) : (z : Bundle P ⊕ Cel P) → PMF (Wide z) := laws (Bundle.law P) (Keyed.Cell.law fun _ => P.μ)
instance [Countable P.V] (z : Cel P) : Countable (Held z) := by cases z <;> infer_instance
/-- Tosses, totals and values go to the box, and the other cells are private. -/
def route : (c : Lot P) → Prog (Ask P ⊕ Bundle P) (Two Told (Bundle.Ans P)) c.Ans
  | .base (.toss s m) => call (R := Two Told (Bundle.Ans P)) (.inl (.ask m s))
  | .base x => call (R := Two Told (Bundle.Ans P)) (.inr x)
  | .name s => call (R := Two Told (Bundle.Ans P)) (.inl (.show s))
  | .own s => call (R := Two Told (Bundle.Ans P)) (.inl (.eval s s rfl))
def place : Bundle P → Bundle P ⊕ Cel P | .toss s m => .inr (.base m s) | x => .inl x
def place' : (x : Bundle P) → Wide (place x) → x.Ans | .site _, y | .toss .., y | .crs _, y => y
theorem embeds_place : Embeds (Bundle.law P) (wideLaw P) place place' where
  inj := by rintro (_ | _ | _) (_ | _ | _) e <;> simp_all [place]
  law := by rintro (_ | _ | _) <;> exact PMF.map_id _

/-! ## The gains pass to the box -/
def isBase : Lot P → Bool | .base _ => true | _ => false
def isToss : Lot P → Bool | .base (.toss ..) => true | _ => false
theorem forwards : Forwards isG isBase (naming (P := P)) := by
  rintro ((⟨s, j, r⟩ | ⟨s, m⟩ | m) | _ | _ | _) z hx <;> try cases hx
  all_goals simp only [naming, host, answer]
  · cases z.com (s, j, r)
    exacts [.inr ⟨.base (.site (s, j)), fun y => (y.1 r, y.2 (y.1 r)), rfl, rfl⟩, .inl ⟨_, rfl⟩]
  · cases z.toss (s, m)
    exacts [.inr ⟨.base (.toss s m), id, rfl, rfl⟩, .inl ⟨_, rfl⟩]
  · cases z.crs m
    exacts [.inr ⟨.base (.crs m), id, rfl, rfl⟩, .inl ⟨_, rfl⟩]
variable {z : State P}
theorem calls_commit (s j r) : Law.Calls (α := P.Fp × P.W) isToss (answer src z (.commit s j r)) 0 := by
  simp only [answer]; cases z.com (s, j, r); exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_crs (m) : Law.Calls (α := P.U) isToss (answer src z (.crs m)) 0 := by
  simp only [answer]; cases z.crs m; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_toss (s m) : Law.Calls (α := P.V) isToss (answer src z (.toss s m)) 1 := by
  simp only [answer]; cases z.toss (s, m); exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_total (s k r) : ∀ l m, Law.Calls isToss (total src z s k r l m) 0
  | [], _ => trivial
  | _ :: l, _ => calls_le (m := 0) (calls_commit ..) (fun _ => calls_ite (calls_total s k r l _) trivial) le_rfl
theorem calls_expand (s m) : Law.Calls isToss (expand src z s m) 1 :=
  calls_le (m := 0) (calls_toss s m) (fun _ => calls_ite (Law.calls_map.2 (calls_crs m)) trivial) le_rfl
theorem calls_piece (s k j) : Law.Calls isToss (piece src z s k j) 0 := by
  refine Law.calls_map.2 ?_
  cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem calls_pieces (s k) : ∀ l, Law.Calls isToss (pieces src z s k l) 0
  | [] => trivial
  | j :: l => calls_le (m := 0) (calls_piece s k j) (fun _ => Law.calls_map.2 (calls_pieces s k l)) le_rfl
theorem calls_naming (x : Call P) (z : State P) (hx : ¬ isG x) : Law.Calls isToss (naming x z) 1 := by
  rcases x with x | ⟨s, j⟩ | ⟨s, j, k⟩ | ⟨s, k, o⟩
  · exact absurd rfl hx
  · simp only [naming, host]
    rcases z.vowed (s, j) with _ | c
    · exact calls_ite (calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_le (n := 0) (m := 0) (calls_sample _)
        (fun _ => calls_le (m := 0) (calls_commit ..) (fun _ => trivial) le_rfl) le_rfl) zero_le_one) fun _ _ => trivial
    · trivial
  · simp only [naming]
    rcases z.vowed (s, j) with _ | ⟨c, _ | y⟩
    · trivial
    · refine fun r _ => calls_ite (calls_le (m := 0) (calls_pieces s k _) (fun o => ?_) zero_le_one) fun _ _ => trivial
      exact ⟨le_rfl, fun m => ⟨le_rfl, fun v => Law.calls_map.2 (calls_ite (calls_crs m) trivial)⟩⟩
    · trivial
  · refine Law.calls_map.2 (calls_le (m := 1) (calls_total s k o _ _) (fun y => ?_) le_rfl)
    rcases y with _ | m
    · trivial
    rcases z.done s with _ | ⟨k', v⟩
    exacts [Law.calls_map.2 (calls_expand s m), calls_ite trivial (Law.calls_map.2 (calls_expand s m))]
theorem costs_of {Q α : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} : ∀ {n}, Law.Calls o p n → Sess.Costs (fun x => (o x).toNat) p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
/-- The layer into the box. -/
abbrev into (P : Plan) := layer (Bundle.law P) (State.init P) naming (fun _ => True) route
theorem bounds_into {B : Caller (Call.Ans P)} {v : Gains} {n t : ℕ} {o : Ask P → Bool} (ask : ∀ m s, o (.ask m s) = true)
    (eval : ∀ s, o (.eval s s rfl) = false) (tell : ∀ s, o (.show s) = false) (b : v.Bounds isG B) (c : Sends isG B n) (l : n ≤ t) :
    (v.under (max · 1) t).Bounds o ((into P).run B) :=
  bounds_layer (k := isToss) (cost := fun x => (!isG x).toNat) forwards (by
      rintro ((x | ⟨s, m⟩ | m) | _ | _) hz <;> try cases hz
      exacts [⟨.inr (.site x), id, by simp, rfl⟩, ⟨.inl (.ask m s), id, by simp [ask], rfl⟩, ⟨.inr (.crs m), id, by simp, rfl⟩])
    (fun x z hx => by simpa [hx] using calls_naming x z hx)
    (by
      rintro ((_ | _ | _) | s | s)
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨Bool.toNat_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
        ⟨(congrArg Bool.toNat (tell s)).le, fun _ => trivial⟩, ⟨(congrArg Bool.toNat (eval s)).le, fun _ => trivial⟩])
    (costs_of (Law.calls_mono (c ()) l)) b

/-! ## Both forms of the box -/
section
variable {τ : Type} (k : (c : Ask P) → τ → Prog (Cel P) Held (Told c × τ)) (c : Bundle P ⊕ Cel P → Prop) (g : (z : Bundle P ⊕ Cel P) → Wide z)
/-- The answers to the cells of the host, with the cells that `c` marks drawn as they are read. -/
def served : (x : Lot P) → τ × Tab (Wide (P := P)) → PMF (x.Ans × τ × Tab (Wide (P := P))) :=
  Common.under (half c (wideLaw P) g) fun x t => (route x).serve (Hop.under (Bundle.Ans P) k) t
theorem chance_into [Countable P.V] [Countable P.U] (t : τ) (a : Bool) (R : ((z : Bundle P ⊕ Cel P) → Wide z) → τ × Tab (Wide (P := P)) → _ → Set P.S → Prop)
    (fit : ∀ g, Fit (served k c g) (fun x => place' x (g (place x))) a (R g)) (first : ∀ g, R g (t, fun _ => none) (fun _ => none) ∅)
    (B : Caller (Call.Ans P)) : (Hop.box (Keyed.Cell.law fun _ => P.μ) t k fun _ => True).chance ((into P).run B) = (gameIn P a false).chance B := by
  rw [Sessions.Desks.through, gameIn, chance_box]
  have u := averages_kept' (ν := wideLaw P) c (fun x t => (route x).serve (Hop.under (Bundle.Ans P) k) t) (fun _ => True)
    (rest naming (fun _ => True) (B ()) (.init P)) t
  have u' := (averages_won (ν := Bundle.law P) (staged (bundles P) a false) (fun _ => True) (B ()) (.init P)).read embeds_place.reads
  have e (g) := (val_rest (served k c g) (fun _ => True) naming (fun _ => True) (B ()) (.init P) (t, fun _ => none)).trans
    (by simpa only [and_self] using val_eq (fit g) (first g) (B ()))
  exact congrArg _ (le_antisymm (u.le' u' fun g => (e g).le) (u'.le' u fun g => (e g).ge))
variable {k c g}
theorem served_side {x : Bundle P} (e : route (.base x) = call (R := Two Told (Bundle.Ans P)) (.inr x)) (off : ¬ c (.inl x)) (u) :
    served k c g (.base x) u = .pure (g (.inl x), u) := by
  simp only [served, Common.under, e, serve_call, Hop.under]
  show ((half c (wideLaw P) g (.inl x) u.2).bind _).map _ = _
  rw [half_off off, PMF.pure_bind]; exact PMF.pure_map ..
/-- A call that the box answers by one cell. -/
theorem served_cell {x : Lot P} {u} (y : Cel P) (f : Held y → x.Ans × τ) (e : (route x).serve (Hop.under (Bundle.Ans P) k) u.1 =
    .ask (.inr y) fun v => .ret (f v)) : served k c g x u = (half c (wideLaw P) g (.inr y) u.2).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  simp only [served, Common.under, e]
  show ((half c (wideLaw P) g (.inr y) u.2).bind _).map _ = _
  rw [PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.pure_map ..)
end
theorem lawWith_lot {τ : Type} (H : (c : Lot P) → τ → PMF (c.Ans × τ)) (s : P.S) (t : τ) :
    lawWith H (lot s) t = (H (.name s) t).bind fun r => (H (.own s) r.2).map fun y => ((r.1, y.1), y.2) := by
  rw [lot, lawWith_call_seq]
  exact congrArg _ (funext fun r => by rw [lawWith_map, lawWith_call])
/-- The table with one more cell. -/
def put (T : Tab (Wide (P := P))) (y : Cel P) (v : Held y) : Tab (Wide (P := P)) := @update _ _ (fun a b => propDecidable (a = b)) T (.inr y) (some v)
theorem put_self (T : Tab (Wide (P := P))) (y : Cel P) (v : Held y) : put T y v (.inr y) = some v := Moment.upd_self
theorem put_ne (T : Tab (Wide (P := P))) {y y' : Cel P} (v : Held y) (h : y' ≠ y) : put T y v (.inr y') = T (.inr y') :=
  Moment.upd_ne fun e => h (Sum.inr.inj e)
def earlyHost : (c : Ask P) → Unit → Prog (Cel P) Held (Told c × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
def isName : Bundle P ⊕ Cel P → Prop | .inr (.name _) => True | _ => False
def isOwn : Bundle P ⊕ Cel P → Prop | .inr (.own ..) => True | _ => False
theorem fit_early (g : (z : Bundle P ⊕ Cel P) → Wide z) : Fit (served earlyHost isName g) (fun x => place' x (g (place x))) false
    fun u w D => w = (fun _ => none) ∧ ∀ s ∉ D, u.2 (.inr (.name s)) = none where
  site x t := served_side rfl id t
  crs m t := served_side rfl id t
  toss := by
    rintro t _ D s m ⟨rfl, -⟩
    rw [served_cell (.base m s) (·, t.1) rfl, half_off id, PMF.pure_map]; rfl
  lot := by
    rintro ⟨u, T⟩ _ D s ⟨rfl, free⟩ new
    refine ⟨fun m _ => (u, put T (.name s) m), ?_, fun m v => ⟨rfl, fun s' n => ?_⟩⟩
    · rw [lawWith_lot, served_cell (.name s) (·, u) rfl, half_none trivial (free s new), PMF.map_comp, PMF.bind_map]
      refine congrArg _ (funext fun m => ?_)
      have : served earlyHost isName g (.own s) (u, put T (.name s) m) =
          .pure (g (.inr (.base m s)), u, put T (.name s) m) := by
        show ((half isName (wideLaw P) g (.inr (.name s)) _).bind _).map _ = _
        rw [half_some trivial (put_self ..), PMF.pure_bind]
        show ((half isName (wideLaw P) g (.inr (.base m s)) _).bind _).map _ = _
        rw [half_off id, PMF.pure_bind]; exact PMF.pure_map ..
      show PMF.map _ (served earlyHost isName g (.own s) (u, put T (.name s) m)) = PMF.map _ (.pure _)
      rw [this, PMF.pure_map, PMF.pure_map]; rfl
    · exact (put_ne _ _ fun e => n (.inl (Keyed.Cell.name.inj e))).trans (free s' fun m => n (.inr m))
/-- The list of the box holds the totals with written values, and the values stand in the cells of their steps. -/
structure Listed (u : List (P.S × P.M) × Tab (Wide (P := P))) (w : P.S × P.M → Option P.V) (D : Set P.S) : Prop where
  mem : ∀ s m, (s, m) ∈ u.1 → s ∈ D ∧ ∃ v, u.2 (.inr (.own s s)) = some v ∧ w (s, m) = some v
  off : ∀ s m, (s, m) ∉ u.1 → w (s, m) = none
  free : ∀ s ∉ D, u.2 (.inr (.own s s)) = none
theorem fit_late {k : (c : Ask P) → List (P.S × P.M) → Prog (Cel P) Held (Told c × List (P.S × P.M))} (late : Lately k)
    (g : (z : Bundle P ⊕ Cel P) → Wide z) : Fit (served k isOwn g) (fun x => place' x (g (place x))) true Listed where
  site x t := served_side rfl id t
  crs m t := served_side rfl id t
  toss := by
    rintro ⟨l, T⟩ w D s m r
    rcases late.ask m s l with ⟨h, mem, rfl, e⟩ | ⟨n, e⟩
    · obtain ⟨-, v, e₁, e₂⟩ := r.mem h m mem
      rw [served_cell (.own h h) (·, l) (by simp only [route, serve_call, Hop.under, e]; rfl), half_some trivial e₁, PMF.pure_map, e₂]; rfl
    · rw [served_cell (.base m s) (·, l) (by simp only [route, serve_call, Hop.under, e]; rfl), half_off id, PMF.pure_map,
        r.off s m fun u => n s u rfl]; rfl
  lot := by
    rintro ⟨l, T⟩ w D s r new
    refine ⟨fun m v => (l ++ [(s, m)], put T (.own s s) v), ?_, fun m v => ⟨fun s' m' u => ?_, fun s' m' u => ?_, fun s' n => ?_⟩⟩
    · rcases late.tell s l with ⟨n, u, -⟩ | ⟨-, e⟩
      · exact absurd (r.mem s n u).1 new
      have : served k isOwn g (.name s) (l, T) = (Common.unif P.M).map fun m => (m, l ++ [(s, m)], T) := by
        simp only [served, Common.under, route, serve_call, Hop.under, e]
        show PMF.map _ (PMF.bind _ _) = _
        rw [PMF.map_bind]
        exact congrArg _ (funext fun m => PMF.pure_map ..)
      rw [lawWith_lot, this, PMF.bind_map]
      refine congrArg _ (funext fun m => ?_)
      dsimp only [Function.comp]
      rw [served_cell (.own s s) (·, l ++ [(s, m)]) (by simp only [route, serve_call, Hop.under, late.eval]; rfl), half_none trivial (r.free s new),
        PMF.map_comp, PMF.map_comp]
      rfl
    · rcases List.mem_append.1 u with u | u
      · obtain ⟨d, v', e₁, e₂⟩ := r.mem s' m' u
        have ne : s' ≠ s := fun e => new (e ▸ d)
        exact ⟨.inr d, v', (put_ne _ _ fun e => ne (Keyed.Cell.own.inj e).1).trans e₁, (update_of_ne (fun e => ne (Prod.mk.inj e).1) ..).trans e₂⟩
      · cases List.mem_singleton.1 u
        exact ⟨.inl rfl, v, put_self .., update_self ..⟩
    · rw [List.mem_append, not_or, List.mem_singleton] at u
      exact (update_of_ne u.2 ..).trans (r.off s' m' u.1)
    · exact (put_ne _ _ fun e => n (.inl (Keyed.Cell.own.inj e).1)).trans (r.free s' fun m => n (.inr m))
end Valued
open Common Common.Hop Valued Sessions.Desks in
theorem values_of (h : KeysAll) : Values := fun P _ _ B v n b c => by
  have := h P.M P.S (fun _ => P.V) (fun _ => P.μ) _ _ (bounds_into (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) b c (t := 2 * (P.N + 1) * (n + 2)) (by nlinarith))
  obtain ⟨k, late, e⟩ := late_box (N := P.M) (may := (Eq : P.S → P.S → Prop)) fun _ => P.μ
  have e' : Keyed.early (N := P.M) (Eq : P.S → P.S → Prop) (fun _ => P.μ) = Hop.box (Keyed.Cell.law fun _ => P.μ) () earlyHost fun _ => True := by
    unfold Keyed.early; congr 1; funext x s; cases x <;> rfl
  rw [e, e', chance_into _ isName () false _ fit_early fun _ => ⟨rfl, fun _ _ => rfl⟩,
    chance_into _ isOwn [] true (fun _ => Valued.Listed) (fit_late late) fun _ => ⟨nofun, fun _ _ _ => rfl, fun _ _ => rfl⟩] at this
  simpa only [Gains.under, max_self, zero_add, one_mul] using this
end Glaze.Game.Quantum.Tossing
