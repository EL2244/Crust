import RobustTables.Statement.Batches.Translator
import MoulinCores.Witness.Engine.Honest.Drive
import MoulinCores.Witness.Engine.Honest.Meet

/-! # An honest batch passes on the functionality

No party is corrupt. The coordinator names the known streams, lets all preparers draw salts, writes the request, starts all preparers on it and drives the rounds on true replies. -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables
open MoulinTables.Run (Frame)
open MoulinCores.Run.Honest (Meet drive host handOn drives)
open MoulinCores.Run.Honest.Drive (forSet foldSet)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : Rules F ∅ C')

/-- One batch on the functionality, for the request `o` with the salts that are drawn. `write` gives the string of a request, and the batch ends with the digest `d`. -/
def honest (o : Request F) (write : Request F → Bytes) (known : (F.setting ∅ C').Program → F.Dg → Sets p.Party p.f → F.Sources × F.Values) (d : F.Dg) :
    Prog (F.setting ∅ C').Both (Both.Ans _) (p.Party → Option (F.setting ∅ C').Result) := do
  let ask := call (R := Both.Ans (F.setting ∅ C'))
  ask (.inr (.fix known))
  let M := o.crew.toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD d)) <$> ask (.inl (.draw j))) o.salt
  let o : Request F := { o with salt := salt }
  let rid ← M.foldlM (fun t j => (fun a : Option (F.Dg × ℕ) => a.elim t (·.1)) <$> ask (.inl (.start j (.inr (write o)) ()))) d
  let _ ← (drive (o.program (X.layout o)) (fun _ _ => 0) rid 1 d).via (handOn id)
  M.foldlM (fun t j => update t j <$> ask (.inl (.result j 1))) fun _ => none
/-- The first state of the functionality, with the hidden streams `t`. -/
def first (t : F.Dg → F.Sources × F.Values) : (F.setting ∅ C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩

variable {X} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {f : (F.setting ∅ C').Func}
theorem host_draw (j) (hf : f.known.isSome) : host X.profile matching hash (.inl (.draw j)) f = (unif F.Dg).map fun a => (some a,
    { f with count := update f.count j (f.count j + 1), salt := update f.salt j (some a), stood := update f.stood j f.store }) := by
  rw [host, user, if_pos ⟨notMem_empty _, hf⟩]; rfl
variable (X) in
/-- The record of a new name. -/
def fresh (f : (F.setting ∅ C').Func) (s : Bytes) (o : Request F) : (F.setting ∅ C').Record :=
  let y : (F.setting ∅ C').Request := ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩
  ⟨.inr s, y, fun k c => ((y.prog.reads k c).bind fun _ => ((f.made (y.source k c).1).bind (· k (y.source k c).2)).map (·.2)).getD 0, f.store.at none, fun _ => none, 0, 0,
    fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
theorem host_start {o : Request F} {s j} (ho : X.request s = some o) (hj : j ∈ o.crew) (hs : f.salt j = some (o.salt j)) {B}
    (hB : (f.records (hash (.name (.inr s)))).getD (fresh X f s o) = B) (hx : B.x = .inr s) (hp : B.priv j = none) : let rid := hash (.name (.inr s))
    host X.profile matching hash (.inl (.start j (.inr s) ())) f = .pure (some (rid, f.count j),
      { f with salt := update f.salt j none, records := update f.records rid (some { B with priv := update B.priv j (some ()) })
               stand := put f.stand j (f.count j) (.joined rid) }) := by
  intro rid
  have fits : Setting.Request.Fits (G := F.setting ∅ C') ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ j (f.salt j) ()
      (fun g k o => if f.holds j g then ((f.made g).bind (· k o)).bind (·.1) else none) (f.stood j) :=
    ⟨hj, hs, trivial, fun k l h => h.elim, fun k x => x.elim, fun k x => x.elim⟩
  simp only [host, user, Rules.profile, ho, Option.map_some, if_pos fits]
  subst hB
  exact congrArg PMF.pure (if_pos ⟨hx, hp⟩)

/-- The batch passes if the program meets the rules of the engine. -/
theorem batch_passes_of (good : ProgramGood) (ok : F.Ok) (rules : X.Ok) (hT : 2 * p.f + 1 ≤ p.T) (o : Request F) (write known d t)
    (reads : ∀ ν, X.request (write { o with salt := ν }) = some { o with salt := ν }) :
    ∀ r ∈ (lawWith (host X.profile matching hash) (honest X o write known d) (first t)).support, ∀ j ∈ o.crew, ∃ out ∈ r.1 j, out.digest = d := by
  change Meet true _ _
  rw [honest, lawWith_seq, lawWith_call, show host X.profile matching hash (.inr (.fix known)) (first t) = .pure ((), { first t with known := some known }) from rfl,
    PMF.pure_bind]
  dsimp only
  generalize hf : ({ first t with known := some known } : (F.setting ∅ C').Func) = f₀
  have k₂ : f₀.known.isSome := by subst hf; rfl
  refine (foldSet (Inv := fun D (u : p.Party → F.Dg) r => ∃ b d e, r = { f₀ with count := b, salt := d, stood := e } ∧
      ∀ j, if j ∈ D then b j = 1 ∧ d j = some (u j) else b j = 0)
    (fun D j u r _ hj hD ⟨b, d, e', hr, i⟩ => ?ga) ⟨f₀.count, f₀.salt, f₀.stood, rfl, fun j => by subst hf; rfl⟩).seq
    fun ⟨salt, r⟩ ⟨co, sl, so, hr, i⟩ => ?gb
  case ga =>
    subst hr
    refine .fmap (.call ?_)
    rw [host_draw j (by exact k₂)]
    refine .map (.of_all fun x _ => ⟨_, _, _, rfl, fun l => ?_⟩)
    have := i l; have := i j
    by_cases z : l = j
    · subst z; simp_all
    · simp_all [update_of_ne z]
  dsimp only at hr i ⊢
  subst hr
  let o' : Request F := { o with salt := salt }; let s := write o'; let rid : F.Dg := hash (.name (.inr s)); let P := o'.program (X.layout o')
  have parse : X.profile.parse (.inr s) = some ⟨P, salt, fun _ c => c.elim⟩ := congrArg (Option.map _) (reads salt)
  obtain ⟨gd, -⟩ := (good p F ∅ C' X ok rules hT).1.good _ _ parse
  let B (D : Finset p.Party) : (F.setting ∅ C').Record := { fresh X f₀ s o' with priv := fun j => if j ∈ D then some () else none }
  have ne : o.crew.Nonempty := card_pos.1 (Nat.succ_pos _ |>.trans_le gd.shape.preparers.2)
  refine (foldSet (Inv := fun D (u : F.Dg) r => (D.Nonempty → u = rid) ∧ ∃ sl' re st,
      r = { f₀ with count := co, salt := sl', stood := so, records := re, stand := st } ∧
      (∀ j ∉ D, sl' j = sl j) ∧ (re rid).getD (fresh X f₀ s o') = B D ∧ (D.Nonempty → re rid ≠ none) ∧ ∀ j ∈ D, st j 1 = .joined rid)
    (fun D j u r _ hj hD ⟨_, sl', re, st, hr, a₁, a₂, _, a₄⟩ => ?gc)
    ⟨fun h => absurd h not_nonempty_empty, sl, f₀.records, f₀.stand, rfl, fun _ _ => rfl, by subst hf; rfl, fun h => absurd h not_nonempty_empty,
      by simp⟩).seq fun ⟨u, r⟩ ⟨hu, sl', re, st, hr, _, a₂, a₃, a₄⟩ => ?gd
  case gc =>
    subst hr
    have := i j; rw [if_pos hj] at this
    refine .fmap (.call ?_)
    rw [host_start (B := B D) (reads salt) hj (by exact (a₁ j hD).trans this.2) (by exact a₂) rfl (if_neg hD)]
    refine .pure ⟨fun _ => rfl, _, _, _, rfl, fun l hl => ?_, ?_, fun _ => by simp [rid, s, o'], fun l hl => ?_⟩
    · simp only [mem_insert, not_or] at hl; exact (update_of_ne hl.1 ..).trans (a₁ l hl.2)
    · erw [update_self, Option.getD_some]
      simp only [B]; congr 1; funext l
      by_cases z : l = j <;> simp [z]
    · by_cases z : l = j
      · subst z; simp [Setting.put, this.1, rid, s, o']
      · simpa [Setting.put, z] using a₄ l (by simpa [z] using hl)
  dsimp only at hr hu ⊢
  subst hr
  obtain rfl := hu ne
  have rec' : re rid = some (B o.crew) := by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (a₃ ne)
    rw [hz] at a₂ ⊢; exact congrArg some a₂
  set f₁ : (F.setting ∅ C').Func := { f₀ with count := co, salt := sl', stood := so, records := re, stand := st } with hf₁
  have dr := drives _ X.profile matching hash P (fun _ _ => 0) rid d 1 id f₁ (B o.crew) (fun _ => ()) true rfl gd.shape gd.meets rfl rfl
    ⟨⟨rec', rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, id, rfl⟩, fun j hj => ⟨if_pos hj, a₄ j hj⟩, by subst hf; rfl⟩
    ⟨fun _ c => c.elim, fun k l => by subst hf; exact zero_mem _⟩ (fun _ _ => trivial) (fun _ _ l => absurd l not_nonempty_empty) (fun _ _ _ _ _ _ => trivial) nofun
  refine dr.seq fun ⟨_, f₂⟩ ⟨⟨e, _, _, _, ps⟩, _, _⟩ => ?_
  refine (foldSet (Inv := fun D (u : p.Party → Option (F.setting ∅ C').Result) r => r = f₂ ∧ ∀ j ∈ D, ∃ out ∈ u j, out.digest = d)
    (fun D j u r _ hj hD ⟨hr, k⟩ => ?_) ⟨rfl, by simp⟩).mono fun _ _ h => h.2
  subst hr
  refine .fmap (.call ?_)
  rw [host, user, ps j hj]
  refine .pure ⟨rfl, fun l hl => ?_⟩
  by_cases z : l = j
  · subst z; exact ⟨_, update_self .., rfl⟩
  · exact (k l (by simpa [z] using hl)).imp fun _ h => ⟨(update_of_ne z ..).trans h.1, h.2⟩

end RobustTables.Batch.Witness
