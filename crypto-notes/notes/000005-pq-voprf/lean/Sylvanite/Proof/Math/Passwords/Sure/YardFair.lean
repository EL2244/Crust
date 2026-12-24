import Sylvanite.Spec.Passwords.YardLive
import Sylvanite.Proof.Math.Passwords.Yard.Lin
import Sylvanite.Proof.Math.Passwords.LiveLin
/-! The notes and the eye of YardLive read neither keys nor sessions. -/
namespace Sylvanite.Pw.Yard
open Final
variable [Raid.Channel] {K St SK K' St' SK' : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)
  (firm : Bool)

/-- What the notes read. -/
def State.face (s : State K St SK) := (s.records, s.book.pw, s.book.keys.map Prod.fst)

theorem yard_linBy {α} (win : ∀ {K St SK}, α → State K St SK → Prop)
    (hw : ∀ {K St SK K' St' SK'} a (s : State K St SK) (s' : State K' St' SK'), s.face = s'.face → (win a s ↔ win a s'))
    (K St SK) : ∃ R, (yard shape rates tenant win).LinBy (K := K) (St := St) (SK := SK) R ∧
      ∀ s s' T, R s s' T → State.face s = State.face s' := by
  obtain ⟨R, a, b, c, d⟩ := yard_linear shape rates tenant (fun x s => x = s.face)
    (fun f g h x s => by simp [State.face, State.map, Raid.Site.map, Function.comp_def]) K St SK
  have e : ∀ s s' T, R s s' T → State.face s = State.face s' := fun s s' T x => by
    have := d (State.face s) s s' T x
    simpa [yard] using this
  exact ⟨R, ⟨a, b, c, fun x s s' T h => by classical exact decide_eq_decide.2 (hw x _ _ (e s s' T h))⟩, e⟩

omit [Raid.Channel] in
theorem Notes.after_face (n : Notes) {s t : State K St SK} {s' t' : State K' St' SK'} (h : s.face = s'.face)
    (h' : t.face = t'.face) (q a) : n.after firm s t q a = n.after firm s' t' q a := by
  simp only [State.face, Prod.mk.injEq] at h h'
  have k (i : ℕ) : s.book.keys[i]?.map Prod.fst = s'.book.keys[i]?.map Prod.fst := by
    rw [← List.getElem?_map, ← List.getElem?_map, h.2.2]
  have w (p) : s.word p = s'.word p := by rw [State.word, State.word, h.2.1]
  have e (c d x p q) : test s c d x p q = test s' c d x p q := by
    unfold test; simp only [k]; rw [w, w, h.1]
  have r (x) : reads s x = reads s' x := by rw [reads, reads, h.1]
  have z (x y u v b) : n.closes t x y u v b = n.closes t' x y u v b := by unfold closes; rw [h'.1]
  unfold after
  rw [show s.word = s'.word from funext w, h.1, show reads s = reads s' from funext r,
    show test s = test s' by funext; exact e .., show n.closes t = n.closes t' by funext; exact z ..]

theorem eye_fair : (eye shape rates tenant firm).Fair := fun K St SK => by
  obtain ⟨R, l, e⟩ := yard_linBy shape rates tenant (fun (_ : Unit) _ => False) (fun _ _ _ _ => .rfl) K St SK
  refine ⟨_, l.watch fun q a s s' t t' T T' x y z => Notes.after_face firm x (e _ _ _ y) (e _ _ _ z) q a, ?_⟩
  intro q a _ _ _ _ _ _ _ _
  cases q
  case answer src _ => cases src <;> exact ⟨rfl, rfl, rfl⟩
  all_goals exact ⟨rfl, rfl, rfl⟩

end Sylvanite.Pw.Yard
