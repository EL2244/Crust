import Ogive.Proof.Terms.ValuesBooks
/-! # Terms: a caller that runs an adversary, as one game -/
noncomputable section
namespace Ogive.Terms
open Classical Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {𝒯 : Terms} {I Q α σ β : Type} {R : Q → Type}
  (f : Prog 𝒯.Call Call.Reply (I × σ)) (h : (x : Q) → σ → Prog 𝒯.Call Call.Reply (R x × σ)) (l : α → σ → Prog 𝒯.Call Call.Reply Bool)

/-- Code of the caller under the host with books. -/
def under (late : Bool) (p : Prog 𝒯.Call Call.Reply (β × σ)) (s : 𝒯.State) : 𝒯.Code (β × σ × 𝒯.State) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (host late) s
/-- The caller's steps and the host with books, as one game. -/
def played (late : Bool) (fin : Bool → 𝒯.State → Prop) : Game I R α :=
  .on (laws 𝒯.ν 𝒯.μ) (under late f .start) (fun x st => under late (h x st.1) st.2)
    fun o st => (fun r => decide (fin r.1 r.2)) <$> (l o st.1).serve (host late) st.2
theorem game_play (late : Bool) (fin : Bool → 𝒯.State → Prop) (A : I → Prog Q R α) :
    (𝒯.game late fin).chance (fun _ => play f h l A) = (played f h l late fin).chance A := by
  unfold game played
  rw [chance_on, chance_on]
  congr 3
  simp only [play, under, pure_bind, serve_seq, serve_serve_pair, bind_map_left, bind_assoc, bind_pure_comp, _root_.map_bind]
theorem plain_eq_via (B : Caller (Call.Reply (𝒯 := 𝒯))) : 𝒯.plain.chance B = (lazy 𝒯.ν ((B ()).via simple) (fun _ => none) true).toReal := by
  rw [plain_eq, Hop.box, chance_on]
  congr 3
  simp only [play, pure_bind, serve_still, bind_map_left, decide_true, Bool.and_true, bind_pure]
theorem plain_play (A : I → Prog Q R α) : 𝒯.plain.chance (fun _ => play f h l A) =
    (Game.on 𝒯.ν (f.via simple) (fun x s => (h x s).via simple) fun o s => (l o s).via simple).chance A := by
  rw [plain_eq_via, chance_on, via_play]

/-! ## At fixed tables -/
variable (late : Bool) (G : 𝒯.Table)
/-- The pure host at fixed tables. -/
def steps (x : 𝒯.Call) (s : 𝒯.State) : PMF (x.Reply × 𝒯.State) := .pure (step late G x s)
theorem fixed_under (p : Prog 𝒯.Call Call.Reply (β × σ)) (s : 𝒯.State) :
    fixed G (under late p s) = (lawWith (steps late G) p s).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [under, fixed_map, fixed_serve]; rfl
theorem eval_under (p : Prog 𝒯.Call Call.Reply (β × σ)) (s : 𝒯.State) :
    eval G (under late p s) = ((runs late G p s).1.1, (runs late G p s).1.2, (runs late G p s).2) := eval_map ..
theorem noDraw_under {p : Prog 𝒯.Call Call.Reply (β × σ)} (n : NoDraw p) (s : 𝒯.State) : NoDraw (under late p s) :=
  noDraw_map _ (noDraw_serve n noDraw_host s)
theorem lawWith_steps {p : Prog 𝒯.Call Call.Reply β} (n : NoDraw p) (s : 𝒯.State) : lawWith (steps late G) p s = .pure (runs late G p s) :=
  (fixed_serve G p s).symm.trans (fixed_runs G n s)
/-- Code on the public oracles, as code of a caller. -/
def asks (p : Prog 𝒯.Z 𝒯.W β) : Prog 𝒯.Call Call.Reply β := p.via fun z => call (R := Call.Reply) (.ask z)
theorem asks_via_simple (p : Prog 𝒯.Z 𝒯.W β) : (asks p).via simple = p := by
  have e (z : 𝒯.Z) : simple (.ask z) = call z := rfl
  rw [asks, via_via]
  simp only [Common.via_call, e]
  exact via_self p
/-- The oracle that public calls read. -/
def State.oracle (s : 𝒯.State) (z : 𝒯.Z) : 𝒯.W z := (s.shown late z).getD (G.pub z)
theorem State.shown_ask (s : 𝒯.State) (a : 𝒯.Vals) (z : 𝒯.Z) (y : 𝒯.W z) : (s.next a (.ask z) y).shown late = s.shown late := rfl
/-- Public code reads one oracle, and changes only the lists of public calls, the charge and the flag. -/
theorem runs_asks (p : Prog 𝒯.Z 𝒯.W β) (s : 𝒯.State) : (runs late G (asks p) s).1 = eval (s.oracle late G) p ∧
    (runs late G (asks p) s).2.made = s.made ∧ (runs late G (asks p) s).2.shut = s.shut ∧ (runs late G (asks p) s).2.written = s.written ∧
    (runs late G (asks p) s).2.tried = s.tried ∧ (runs late G (asks p) s).2.noted = s.noted ∧ (runs late G (asks p) s).2.facts = s.facts ∧
    (runs late G (asks p) s).2.asked = asked (s.oracle late G) p ++ s.asked := by
  induction p generalizing s with
  | ret b => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | draw q k ih => exact ih _ s
  | ask z k ih =>
    have e : runs late G (asks (.ask z k)) s = runs late G (asks (k (s.oracle late G z))) (s.next (val late G) (.ask z) (s.oracle late G z)) := by
      refine (runs_bind G (call (R := Call.Reply) (.ask z)) _).trans ?_
      rw [runs_call]; rfl
    rw [e]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := ih (s.oracle late G z) (s.next (val late G) (.ask z) (s.oracle late G z))
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈.trans (List.append_assoc _ [z] _).symm⟩
end Ogive.Terms
