import Graupel.Turns.Crew.Proof.BoxBase
/-! # The box: the cell at the key of a rest and the cell of its own may change places -/
noncomputable section
namespace Graupel.Turns.Crew.Sealed
open Classical Function Common Common.Hop
open Common.Hop.Key (avg_bind' avg_mono)
open scoped ENNReal
variable {S : Setting} {α : Type} {μ : ℝ} {ω : S.Ω} {T T' : Table S}

def Full (ω : S.Ω) (T : Table S) (x : S.X) : Prop := ∀ c ∈ S.needs ω x, T (.piece c) ≠ none
def keyAt (ω : S.Ω) (T : Table S) (x : S.X) : Option S.K := S.key ω x fun c => (T (.piece c)).getD (Classical.arbitrary _)
def Swapped (ω : S.Ω) (T T' : Table S) (x : S.X) : Prop :=
  Full ω T x ∧ ∀ o, get T o x = get T' (Equiv.swap (keyAt ω T x) none o) x
structure Mirror (ω : S.Ω) (T T' : Table S) : Prop where
  (other : ∀ z, T (.other z) = T' (.other z)) (piece : ∀ c, T (.piece c) = T' (.piece c))
  rest : ∀ x, Swapped ω T T' x ∨ ∀ o, get T o x = none ∧ get T' o x = none
theorem get_update (c : Cell S) (v) (h : (∀ x, c ≠ .own x) ∧ ∀ k x, c ≠ .base k x) (o x) :
    get (update T c v) o x = get T o x := by
  cases o <;> simp only [get] <;> rw [update_of_ne]
  exacts [(h.1 _).symm, (h.2 _ _).symm]
theorem Mirror.addOther (h : Mirror ω T T') (z v) : Mirror ω (update T (.other z) v) (update T' (.other z) v) := by
  have p (U : Table S) (c) : update U (.other z) v (.piece c) = U (.piece c) := by rw [update_of_ne]; exact nofun
  refine ⟨fun y => ?_, fun c => by rw [p, p, h.piece], fun x => ?_⟩
  · by_cases e : y = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne fun u => e (by cases u; rfl), update_of_ne fun u => e (by cases u; rfl), h.other]
  · simp only [Swapped, Full, keyAt, p, get_update (.other z) v ⟨nofun, nofun⟩]; exact h.rest x
theorem keyAt_add (fit : S.Fits μ) {c x} (new : T (.piece c) = none) (full : Full ω T x) (v) :
    keyAt ω (update T (.piece c) v) x = keyAt ω T x := fit.reads _ _ _ _ fun d m => by
  rw [update_of_ne fun u => full d m (by cases u; exact new)]
theorem Mirror.addPiece (fit : S.Fits μ) (h : Mirror ω T T') {c} (new : T (.piece c) = none) (v) :
    Mirror ω (update T (.piece c) (some v)) (update T' (.piece c) (some v)) := by
  refine ⟨fun z => by rw [update_of_ne, update_of_ne, h.other] <;> exact nofun, fun d => ?_, fun x => ?_⟩
  · by_cases e : d = c
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne fun u => e (by cases u; rfl), update_of_ne fun u => e (by cases u; rfl), h.piece]
  · simp only [Swapped, get_update (.piece c) (some v) ⟨nofun, nofun⟩]
    refine (h.rest x).imp_left fun u => ⟨fun d m => ?_, by rw [keyAt_add fit new u.1]; exact u.2⟩
    rw [update_of_ne fun e => u.1 d m (by cases e; exact new)]; exact u.1 d m
theorem tied_other (h : Mirror ω T T') (z) : Tied (call (R := Cell.Ans S) (Cell.other z)) T (call (Cell.other z)) T'
    fun r r' => r.1 = r'.1 ∧ Mirror ω r.2 r'.2 :=
  tied_call _ (h.other z) (fun _ _ => ⟨rfl, h⟩) fun _ _ => ⟨rfl, h.addOther ..⟩
theorem tied_piece (fit : S.Fits μ) (h : Mirror ω T T') (c) : Tied (call (R := Cell.Ans S) (Cell.piece c)) T (call (Cell.piece c)) T'
    fun r r' => r.1 = r'.1 ∧ Mirror ω r.2 r'.2 ∧ Ext T r.2 ∧ r.2 (.piece c) = some r.1 :=
  tied_call _ (h.piece c) (fun _ e => ⟨rfl, h, .refl _, e⟩) fun new _ => ⟨rfl, h.addPiece fit new _, ext_update new _, by simp only [update_self]⟩
theorem tied_pieces (fit : S.Fits μ) (l : List S.C) : ∀ {T T' : Table S}, Mirror ω T T' → Tied (pieces l) T (pieces l) T'
    fun r r' => r.1 = r'.1 ∧ Mirror ω r.2 r'.2 ∧ Ext T r.2 ∧ ∀ c ∈ l, r.2 (.piece c) = some (lookup r.1 c) := by
  induction l with
  | nil => exact fun h => .done ⟨rfl, h, .refl _, nofun⟩
  | cons c l ih =>
    intro T T' h
    rw [pieces_cons]
    refine (tied_piece fit h c).bind fun r r' ⟨e, m, x, at'⟩ => (ih m).bind fun u u' ⟨e', m', x', all⟩ =>
      .done ⟨by rw [e, e'], m', x.trans x', fun d md => ?_⟩
    by_cases eq : c = d
    · subst eq; rw [x' _ _ at']; simp [lookup]
    · rw [all d ((List.mem_cons.1 md).resolve_left (Ne.symm eq))]; simp [lookup, eq]
theorem tied_look (fit : S.Fits μ) (h : Mirror ω T T') (x) : Tied (look S ω x) T (look S ω x) T'
    fun r r' => r.1 = r'.1 ∧ Mirror ω r.2 r'.2 ∧ Swapped ω r.2 r'.2 x ∧ r.1 = keyAt ω r.2 x := by
  rw [look_eq]
  refine .map ((tied_pieces fit _ h).mono fun r r' ⟨e, m, _, all⟩ => ⟨by rw [e], m, ?_, fit.reads _ _ _ _ fun c mc => by rw [all c mc]; rfl⟩)
  exact (m.rest x).elim id fun u => ⟨fun c mc => by rw [all c mc]; nofun, fun o => (u o).1.trans (u _).2.symm⟩
theorem tied_rd (h : Mirror ω T T') {x} (s : Swapped ω T T' x) (o) : Tied (rd o x) T (rd (Equiv.swap (keyAt ω T x) none o) x) T'
    fun r r' => r.1 = r'.1 ∧ Mirror ω r.2 r'.2 := fun F F' le => by
  rw [avg_rd, avg_rd, ← s.2]
  cases e : get T o x with
  | some y => exact le _ _ ⟨rfl, h⟩
  | none =>
    refine avg_mono _ fun y => le _ _ ⟨rfl, fun z => by simp only [put_other, h.other], fun c => by simp only [put_piece, h.piece],
      fun x' => ?_⟩
    by_cases ex : x' = x
    · subst ex
      refine .inl ⟨fun c m => by simp only [put_piece]; exact s.1 c m, fun o' => ?_⟩
      simp only [keyAt, put_piece, get_put, and_true, (Equiv.injective _).eq_iff]
      exact ite_congr rfl (fun _ => rfl) fun _ => s.2 o'
    · simp only [Swapped, Full, keyAt, put_piece, get_put, ex, and_false, if_false]; exact h.rest x'

/-- The early world with the key formed at each call. If own holds, the cell of the rest's own stands for the cell at its key. -/
def both (own guard : Bool) (ω : S.Ω) : (x : Call S) → List S.C → Code S (x.Reply S × List S.C)
  | .eval x, s => (·, s) <$> (look S ω x >>= fun k => rd (if own then none else k) x)
  | .ask k x, s => (·, s) <$> (look S ω x >>= fun k' => rd (if own ∧ k' = some k then none else some k) x)
  | x, s => host S false guard ω x s
def gameWith (h : S.Ω → (x : Call S) → List S.C → Code S (x.Reply S × List S.C)) : Game S.Ω (Call.Reply S) Bool := .on (Cell.dist S)
  ((fun ω => (ω, ω, [])) <$> S.start.via fun z => call (R := Cell.Ans S) (Cell.other z))
  (fun x s => (fun y => (y.1, s.1, y.2)) <$> h s.1 x s.2) fun b _ => pure b
theorem tied_both (fit : S.Fits μ) (own guard : Bool) (h : Mirror ω T T') (x : Call S) (s) :
    Tied (both own guard ω x s) T (both (!own) guard ω x s) T' fun r r' => r.1 = r'.1 ∧ Mirror ω r.2 r'.2 := by
  have read (x : S.X) (o o' : Option S.K → Option S.K) (e : ∀ k, o' k = Equiv.swap k none (o k)) :
      Tied ((·, s) <$> (look S ω x >>= fun k => rd (o k) x)) T ((·, s) <$> (look S ω x >>= fun k => rd (o' k) x)) T'
        fun r r' => r.1 = r'.1 ∧ Mirror ω r.2 r'.2 := by
    refine .map ((tied_look fit h x).bind fun r r' ⟨e₁, m, sw, e₂⟩ => ?_)
    rw [← e₁, e, e₂]
    exact (tied_rd m sw _).mono fun _ _ u => ⟨by rw [u.1], u.2⟩
  rcases x with z | c | x | ⟨k, x⟩ | ⟨k, x⟩
  · exact .map ((tied_other h z).mono fun _ _ u => ⟨by rw [u.1], u.2⟩)
  · exact .map ((tied_piece fit h c).mono fun _ _ u => ⟨by rw [u.1], u.2.1⟩)
  · exact read x _ _ fun k => by cases own <;> simp
  · refine read x _ _ fun k' => ?_
    by_cases e : k' = some k
    · subst e; cases own <;> simp
    · simp only [e, and_false, if_false]; exact (Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (Option.some_ne_none k)).symm
  · refine .map ?_
    split_ifs
    · exact .done ⟨rfl, h⟩
    · exact .map ((tied_look fit h x).mono fun _ _ u => ⟨by rw [u.1], u.2.1⟩)
theorem tied_start [Nonempty S.Ω] (p : Prog S.O S.V α) : ∀ {T T' : Table S}, (∀ ω, Mirror ω T T') →
    Tied (p.via fun z => call (R := Cell.Ans S) (Cell.other z)) T (p.via fun z => call (R := Cell.Ans S) (Cell.other z)) T'
      fun r r' => r.1 = r'.1 ∧ ∀ ω, Mirror ω r.2 r'.2 := by
  induction p with
  | ret a => exact fun h => .done ⟨rfl, h⟩
  | draw q k ih =>
    intro T T' h F F' le
    refine ((congrArg (avg · F) (lazyT_draw ..)).trans (avg_bind' ..)).trans_le (le_of_le_of_eq (avg_mono _ fun b => ih b h F F' le) ?_)
    exact ((congrArg (avg · F') (lazyT_draw ..)).trans (avg_bind' ..)).symm
  | ask z k ih =>
    intro T T' h
    refine Tied.bind (P := fun r r' => r.1 = r'.1 ∧ ∀ ω, Mirror ω r.2 r'.2) (tied_call _ ((h (Classical.arbitrary _)).other z)
      (fun _ _ => ⟨rfl, h⟩) fun _ _ => ⟨rfl, fun ω => (h ω).addOther ..⟩) fun r r' u => ?_
    rw [← u.1]; exact ih _ u.2
theorem swap_le (fit : S.Fits μ) (own guard : Bool) (D : Caller S) :
    (gameWith (both own guard)).chance D ≤ (gameWith (both (!own) guard)).chance D := by
  have : Nonempty S.Ω := ⟨(lazy S.ν S.start fun _ => none).support_nonempty.some⟩
  refine chance_le (gameWith (both own guard)) (gameWith (both (!own) guard))
    (fun (s t : (S.Ω × List S.C) × Table S) => s.1 = t.1 ∧ Mirror s.1.1 s.2 t.2) (fun F F' le => ?_) (fun x s t F F' r le => ?_)
    (fun a s t _ => by cases a <;> exact le_of_eq rfl) D
  · have start := tied_start (T := fun _ => none) (T' := fun _ => none) S.start fun ω =>
      (⟨fun _ => rfl, fun _ => rfl, fun x => .inr fun o => by cases o <;> exact ⟨rfl, rfl⟩⟩ : Mirror ω _ _)
    simp only [gameWith, Game.on, raise_lower]
    exact Tied.map (f := fun ω => (ω, ω, ([] : List S.C))) (f' := fun ω => (ω, ω, ([] : List S.C)))
      (Q := fun r r' => r.1 = r'.1 ∧ Mirror r.1.2.1 r.2 r'.2) (start.mono fun r r' u => ⟨by rw [u.1], u.2 _⟩) _ _
      fun r r' u => by rw [← u.1]; exact le _ _ _ ⟨rfl, u.2⟩
  · obtain ⟨⟨ω, l⟩, T⟩ := s; obtain ⟨_, T'⟩ := t; obtain ⟨rfl, m⟩ := r
    refine (Key.avg_map ..).trans_le (le_of_le_of_eq ?_ (Key.avg_map ..).symm)
    simp only [gameWith, Game.on, raise_lower]
    exact Tied.map (f := fun y : x.Reply S × List S.C => (y.1, ω, y.2)) (f' := fun y : x.Reply S × List S.C => (y.1, ω, y.2))
      (Q := fun r r' => r.1 = r'.1 ∧ r.1.2.1 = ω ∧ Mirror ω r.2 r'.2)
      ((tied_both fit own guard m x l).mono fun r r' u => ⟨by rw [u.1], rfl, u.2⟩) _ _
      fun r r' u => by rw [← u.1]; exact le _ _ _ ⟨rfl, u.2.1 ▸ u.2.2⟩
end Graupel.Turns.Crew.Sealed
