import Glaze.Game.Quantum.Proof.Tosses.SecretsEarly
import Glaze.Game.Proof.Sessions.StepsCosts
/-! # The secrets of late commitments stay hidden until they are shown -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Classical Function Finset
open Common.Hop.Moment (rest chance_box)
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
open Sessions.Desks (Lock fixed_via won good averages_won Averages Reads Embeds won_ne_top Lately late_box val_rest layer bounds_layer through_still)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
namespace Secret
variable {P : Plan}

abbrev Spot (P : Plan) := P.S × P.Id
abbrev KeyCall (P : Plan) := Keyed.Call (H := Spot P) (X := Spot P) P.Rnd Eq
abbrev KeyReply : KeyCall P → Type := Keyed.Call.Reply (fun _ => P.Fp × P.W) _
abbrev KeyCell (P : Plan) := Keyed.Cell P.Rnd (Spot P) (Spot P)
abbrev KeyAns : KeyCell P → Type := Keyed.Cell.Ans fun _ => P.Fp × P.W
abbrev Wide (P : Plan) : Hash P ⊕ KeyCell P → Type := Two (Hash.Ans P) KeyAns
abbrev Wide.law (P : Plan) : (z : Hash P ⊕ KeyCell P) → PMF (Wide P z) := laws (hashLaw P) (Keyed.Cell.law fun _ => Common.unif (P.Fp × P.W))
instance (z : KeyCell P) : Countable (KeyAns z) := by cases z <;> infer_instance
/-- Commitments and secrets go to the box, and tosses and seeds are private. -/
def toBox : (z : Cel P) → Prog (KeyCall P ⊕ Hash P) (Two KeyReply (Hash.Ans P)) z.Ans
  | .hash (.commit s j r) => call (R := Two KeyReply (Hash.Ans P)) (.inl (.ask r (s, j)))
  | .hash (.toss s m) => call (R := Two KeyReply (Hash.Ans P)) (.inr (.toss s m))
  | .hash (.crs m) => call (R := Two KeyReply (Hash.Ans P)) (.inr (.crs m))
  | .own a => call (R := Two KeyReply (Hash.Ans P)) (.inl (.eval a a rfl))
  | .name a => call (R := Two KeyReply (Hash.Ans P)) (.inl (.show a))
def place : Cel P → Hash P ⊕ KeyCell P
  | .hash (.commit s j r) => .inr (.base r (s, j)) | .hash (.toss s m) => .inl (.toss s m) | .hash (.crs m) => .inl (.crs m)
  | .own a => .inr (.own a a) | .name a => .inr (.name a)
def place' : (z : Cel P) → Wide P (place z) → z.Ans
  | .hash (.commit ..), y | .hash (.toss ..), y | .hash (.crs _), y | .own _, y | .name _, y => y
theorem embeds_place : Embeds Cel.law (Wide.law P) place place' where
  inj := by rintro ((_ | _ | _) | _ | _) ((_ | _ | _) | _ | _) e <;> simp_all [place]
  law := by rintro ((_ | _ | _) | _ | _) <;> exact PMF.map_id _

/-! ## The late box -/
/-- The halves of the cell of a site. -/
def parts (g : (z : Cel P) → z.Ans) : (z : _) → Halves P z
  | .inl x => g (.hash x) | .inr (.inl a) => (g (.own a)).1 | .inr (.inr a) => (g (.own a)).2
structure Listed (g : (z : Cel P) → z.Ans) (u : State P × List (Spot P × P.Rnd)) (t : State P) : Prop where
  blank : ∀ x, written u.1 x = none
  toss : ∀ x, t.toss x = none
  crs : ∀ x, t.crs x = none
  done : u.1.done = t.done
  vowed : u.1.vowed = t.vowed
  com : ∀ s j r, t.com (s, j, r) = if ((s, j), r) ∈ u.2 then some (g (.own (s, j))) else none
  shut : ∀ a, (∀ c r, t.vowed a ≠ some (c, some r)) → ∀ r, (a, r) ∉ u.2
  print : ∀ a c, t.vowed a = some (c, none) → c.1 = (g (.own a)).1
variable {k : (c : KeyCall P) → List (Spot P × P.Rnd) → Prog (KeyCell P) KeyAns (KeyReply c × List (Spot P × P.Rnd))}
theorem Listed.bound {g z l t} (h : Listed (P := P) g (z, l) t) {a} (e : t.vowed a = none) (c o) (ho : o = none → c.1 = (g (.own a)).1) :
    Listed g (bound z a c o, l) (bound t a c o) := by
  refine ⟨fun x => by simp only [written_bound]; exact h.blank x, h.toss, h.crs, h.done, congrArg (update · a _) h.vowed, h.com, fun b => ?_,
    fun b c' => ?_⟩ <;> by_cases q : b = a
  · exact fun _ => h.shut b (by simp [q, e])
  · simpa [Secret.bound, q] using h.shut b
  · simp only [Secret.bound, q, update_self]; rintro ⟨⟩; exact q ▸ ho rfl
  · simpa [Secret.bound, q] using h.print b c'
theorem listed_step (late : Lately k) (G : (z : _) → Wide P z) (x : Call P) (u t) (h : Listed (fun z => place' z (G (place z))) u t) :
    Lock (Listed fun z => place' z (G (place z)))
      (Common.under (fun z l => fixed G ((toBox z).serve (Hop.under (Hash.Ans P) k) l)) keyed x u)
      (fixed (parts fun z => place' z (G (place z))) (split x t)) := by
  obtain ⟨z, l⟩ := u
  generalize hg : (fun z => place' z (G (place z))) = g at h ⊢
  have own (a : Spot P) : g (.own a) = G (.inr (.own a a)) := hg ▸ rfl
  have r (x : Hash P) : fixed (parts g) (answer ((direct P).via left) t x) = .pure ((written t x).getD (g (.hash x))) := by
    rw [answer_via, told_fixed (f := fun x => g (.hash x)) (fun _ => rfl)]
  have q (x : Hash P) : lawWith (fun z l => fixed G ((toBox z).serve (Hop.under (Hash.Ans P) k) l)) (answer ((direct P).via up) z x) l =
      .pure ((written t x).getD (g (.hash x)), l) := by
    rw [answer_via, told, show written z x = none from h.blank x]
    refine (lawWith_call _ (Cel.hash x) l).trans ?_
    rcases x with ⟨s, j, o⟩ | ⟨s, m⟩ | m
    · simp only [toBox, serve_call, Hop.under, written, h.com]
      rcases late.ask o (s, j) l with ⟨_, m, rfl, e⟩ | ⟨n, e⟩
      · rw [e, if_pos m, own]; rfl
      · rw [e, if_neg fun m => n _ m rfl, ← hg]; rfl
    · simp only [written, h.toss, ← hg]; rfl
    · simp only [written, h.crs, ← hg]; rfl
  have vw (a) : z.vowed a = t.vowed a := congrFun h.vowed a
  rcases x with x | ⟨a, j⟩ | ⟨a, j, κ⟩ | ⟨a, κ, o⟩
  · rw [under_told q (h := keyed) (x := Call.G x) (p := call x) (o := id) (n := fun _ => z) (host_G _ _ false _), show split (.G x) t = _ from host_G _ _ false _,
      fixed_told r]
    exact Lock.map _ fun _ => h
  · rcases e : t.vowed (a, j) with _ | c
    swap
    · exact sure (r := c.1) (by simp only [Common.under, keyed, vw, e]; exact PMF.pure_map ..) (by simp only [split, e]; rfl) h
    by_cases m : j ∈ P.late a
    · simp only [Common.under, keyed, split, vw, e, if_pos m]
      show Lock _ (((Common.unif P.M).bind fun x => (fixed G ((toBox (.own (a, j))).serve (Hop.under (Hash.Ans P) k) l)).bind _).map _)
        ((Common.unif P.W).bind _)
      have ev : fixed G ((toBox (.own (a, j))).serve (Hop.under (Hash.Ans P) k) l) = .pure (g (.own (a, j)), l) := by
        simp only [toBox, serve_call, Hop.under, late.eval, own]; rfl
      rw [ev, ← unif_map_equiv (P.enc.trans (Equiv.addLeft (g (.own (a, j))).2)), PMF.bind_map, PMF.map_bind]
      refine Lock.bind _ fun x => ?_
      rw [PMF.pure_bind]
      exact sure (PMF.pure_map ..) rfl (h.bound e _ none fun _ => rfl)
    · rw [under_told q (h := keyed) (x := Call.commit a j) (p := vowing a j) (o := (·.1)) (n := fun y => bound z (a, j) y.1 (some y.2)) (by
        simp only [keyed, vw, e, if_neg m]; exact vow_eq ..)]
      simp only [split, e, if_neg m]
      rw [vow_eq, fixed_told r]
      exact Lock.map _ fun y => h.bound e _ _ nofun
  · rcases e : t.vowed (a, j) with _ | ⟨c, _ | o⟩
    · exact sure (r := default) (by simp only [Common.under, keyed, vw, e]; exact PMF.pure_map ..) (by simp only [split, e]; rfl) h
    · have shut := h.shut (a, j) (by simp [e])
      simp only [Common.under, keyed, split, vw, e]
      show Lock _ (((fixed G ((toBox (.name (a, j))).serve (Hop.under (Hash.Ans P) k) l)).bind _).map _) ((Common.unif P.Rnd).bind _)
      have ev : fixed G ((toBox (.name (a, j))).serve (Hop.under (Hash.Ans P) k) l) = (Common.unif P.Rnd).map fun o => (o, l ++ [((a, j), o)]) := by
        simp only [toBox, serve_call, Hop.under]
        rcases late.tell (a, j) l with ⟨n, m, -⟩ | ⟨-, e⟩
        exacts [absurd m (shut n), by rw [e]; rfl]
      rw [ev, PMF.bind_map, PMF.map_bind]
      refine Lock.bind _ fun o => sure (PMF.pure_map ..) rfl ⟨fun x => by simp only [written_bound]; exact h.blank x, h.toss, h.crs, h.done,
        congrArg (update · (a, j) _) h.vowed, fun s i o' => ?_, fun b => ?_, fun b c' => ?_⟩
      · by_cases w : (s, i, o') = (a, j, o)
        · cases w; simp [shown, parts, h.print _ _ e]
        · have : ((s, i), o') ≠ ((a, j), o) := fun w' => w (by cases w'; rfl)
          simpa [shown, w, this] using h.com s i o'
      · by_cases w : b = (a, j)
        · simp [shown, w]
        · simpa [shown, w] using h.shut b
      · by_cases w : b = (a, j)
        · simp [shown, w]
        · simpa [shown, w] using h.print b c'
    · exact sure (r := o) (by simp only [Common.under, keyed, vw, e]; exact PMF.pure_map ..) (by simp only [split, e]; rfl) h
  · rw [under_told q (h := keyed) (x := Call.read a κ o) (p := look (t.done a) a κ o) (o := id) (n := fun _ => z) (by
      rw [← h.done]; exact host_read _ _ false ..), show split (.read a κ o) t = _ from host_read _ _ false .., fixed_told r]
    exact Lock.map _ fun _ => h

/-- The cell of a site, as two cells. -/
def joined (g : (z : _) → Halves P z) : (z : Cel P) → z.Ans
  | .hash x => g (.inl x) | .own a => (g (.inr (.inl a)), g (.inr (.inr a))) | .name _ => default
abbrev Paired (P : Plan) : Hash P ⊕ Spot P → Type := Two (Hash.Ans P) fun _ => P.Fp × P.W
abbrev Paired.law (P : Plan) : (z : Hash P ⊕ Spot P) → PMF (Paired P z) := laws (hashLaw P) fun _ => Common.unif (P.Fp × P.W)
def halve : (z : _) → Prog _ (Paired P) (Halves P z)
  | .inl x => call (R := Paired P) (.inl x) | .inr (.inl a) => Prod.fst <$> call (R := Paired P) (.inr a)
  | .inr (.inr a) => Prod.snd <$> call (R := Paired P) (.inr a)
def cut (g : (z : _) → Paired P z) : (z : _) → Halves P z
  | .inl x => g (.inl x) | .inr (.inl a) => (g (.inr a)).1 | .inr (.inr a) => (g (.inr a)).2
theorem reads_halves : Reads (Paired.law P) (Halves.law P) fun g z => eval g (halved z) := fun p =>
  ⟨_, (tables.2.2.1 _ _ Bool _ (hashLaw P) _ _ _ _ p).trans (by rw [Paired.law, unif_prod]),
    fun _ => fixed_via (fun z => by cases z <;> rfl) p⟩
theorem late_le [Countable P.V] [Countable P.U] (late : Lately k) (p : Prog (Call P) (Call.Ans P) Bool) :
    won (Wide.law P) (fun z l => (toBox z).serve (Hop.under (Hash.Ans P) k) l) (fun _ => True) (rest keyed (fun _ => True) p (.init P)) [] ≤
      won (Halves.law P) split (fun _ => True) p (.init P) := by
  have u : Averages (Paired.law P) (won (Paired.law P) (fun x s => (split x s).via halve) (fun _ => True) p (.init P)) fun g =>
      val (fun x s => fixed (cut g) (split x s)) (good fun _ => True) p (.init P) := by
    have := averages_won (ν := Paired.law P) (fun x s => (split x s).via halve) (fun _ => True) p (.init P)
    have e (g : (z : _) → Paired P z) (x : Call P) (s) : fixed g ((split x s).via halve) = fixed (cut g) (split x s) :=
      fixed_via (fun z => by rcases z with _ | _ | _ <;> rfl) _
    simpa only [e] using this
  have e : Embeds (Paired.law P) Cel.law (Sum.elim .hash .own) fun | .inl _, y | .inr _, y => y :=
    ⟨by rintro (_ | _) (_ | _) e <;> simp_all, by rintro (_ | _) <;> exact PMF.map_id _⟩
  refine ((averages_won ..).le' ((u.read e.reads).read embeds_place.reads) fun G => ?_).trans
    ((u.read reads_halves).le' (averages_won ..) fun g => le_of_eq ?_)
  · rw [val_rest]
    refine (val_le_rel (fin' := good fun _ => True) (Listed fun z => place' z (G (place z))) (fun _ _ _ _ => ind_mono fun u => ⟨u.1, trivial⟩)
      (fun x s u F F' r => listed_step late G x s u r F F') p (.init P, []) (.init P)
      ⟨fun x => by cases x <;> rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ _ => by simp [State.init], by simp, fun _ _ h => (nomatch h)⟩).trans_eq ?_
    congr 1
  · congr 1; funext x s; congr 1; funext z; rcases z with _ | _ | _ <;> rfl

/-! ## Counts -/
theorem calls_answer (z : State P) (x : Hash P) : Law.Calls (fun _ => true) (answer ((direct P).via up) z x) (1 * (true : Bool).toNat) := by
  rw [answer_via, told]; cases written z x; exacts [calls_one _, trivial]
theorem calls_keyed (x : Call P) (z : State P) (hx : ¬ isG x) : Law.Calls (fun _ => true) (keyed x z) (P.N + 2) := by
  rcases x with x | ⟨a, j⟩ | ⟨a, j, κ⟩ | ⟨a, κ, o⟩
  · cases hx rfl
  · simp only [keyed]
    rcases z.vowed (a, j) with _ | c
    · refine calls_ite (fun _ _ => ⟨by simp, fun _ => trivial⟩) ?_
      rw [vow_eq, Law.calls_map]
      exact Law.calls_mono (calls_via (calls_vowing a j) (calls_answer z)) (by omega)
    · trivial
  · simp only [keyed]
    rcases z.vowed (a, j) with _ | ⟨c, _ | o⟩
    exacts [trivial, ⟨by simp, fun _ => trivial⟩, trivial]
  · rw [show keyed (.read a κ o) z = _ from host_read _ _ false .., Law.calls_map]
    exact Law.calls_mono (calls_via (calls_look ..) (calls_answer z)) (by omega)
theorem forwards_keyed : Forwards isG (· matches .hash _) (keyed (P := P)) := by
  rintro (x | _ | _ | _) z hx <;> try cases hx
  have e : keyed (.G x) z = (·, z) <$> told up z x := by rw [← answer_via]; rfl
  rw [e, told]
  cases written z x
  exacts [.inr ⟨.hash x, id, rfl, rfl⟩, .inl ⟨_, rfl⟩]
end Secret
open Secret in
theorem secrets_of (h : KeysAll) : Secrets := by
  intro P _ _ B v n b c μ
  have := h P.Rnd (P.S × P.Id) (fun _ => P.Fp × P.W) (fun _ => Common.unif _) _ _ <|
    bounds_layer (ν₀ := hashLaw P) (s := .init P) (ok := fun _ => True) (r := toBox) (k := fun _ => true)
      (cost := fun x => (P.N + 2) * (!isG x).toNat) (w := 2 * (P.N + 1) * (n + 2)) forwards_keyed (by
      rintro ((⟨s, j, r⟩ | ⟨s, m⟩ | m) | _ | _) hz <;> try cases hz
      exacts [⟨.inl (.ask r (s, j)), id, by simp, rfl⟩, ⟨.inr (.toss s m), id, by simp, rfl⟩, ⟨.inr (.crs m), id, by simp, rfl⟩])
    (fun x s hx => by simpa [hx] using calls_keyed x s hx)
    (by rintro ((_ | _ | _) | _ | _) <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩)
    ((Sess.Costs.of_marked (c ()) (P.N + 2)).mono (by nlinarith)) b
  obtain ⟨k, late, e⟩ := late_box (N := P.Rnd) (H := P.S × P.Id) (may := Eq) fun _ : P.S × P.Id => Common.unif (P.Fp × P.W)
  rw [Keyed.early, e, through_still embeds_place sowing (by rintro ((_ | _ | _) | _ | _) <;> rfl) trivial, Sessions.Desks.through] at this
  simp only [Gains.under, max_self, zero_add, one_mul] at this
  rw [realGame, game₁, chance_box, chance_box]
  refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono won_ne_top (real_le _))).trans (this.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)) le_rfl))
  exact ENNReal.toReal_mono won_ne_top ((late_le late _).trans (split_le _))
end Glaze.Game.Quantum.Tossing
