import MoulinHelped.Sealed.OnBytes.Proof.CoreSealing
import MoulinHelped.Sealed.OnBytes.Proof.CoreReplyTake
import MoulinHelped.Sealed.OnBytes.Proof.CorePlain
import MoulinHelped.Sealed.OnBytes.Proof.CoreSignA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ} {a a' b b' : Proc G} {H : Hist G}

theorem Shadow.aged (h : Shadow a a') (h' : Shadow b b') : Shadow (aged a b) (aged a' b') ∧ stamp a' b' = stamp a b := by
  have d := h'.public.1
  have e : a'.age = a.age := by rw [h.1]
  refine ⟨⟨?_, h'.2⟩, ?_⟩
  · simp only [Core.aged, d, e]; rw [h'.1]
  · simp only [stamp, d, e]; rw [h'.1]
theorem Shadow.took (h : Shadow a a') {th r μ μ'} (s : Shade μ μ') : Shadow (took' a th r μ) (took' a' th r μ') := ⟨by simp only [took']; rw [h.1], s, h.2.2⟩
theorem Shadow.live (h : Shadow a a') (c : Bool) : Shadow { a with live := c } { a' with live := c } := ⟨by rw [h.1], h.2⟩
theorem Shadow.last (h : Shadow a a') : lastIn i a' = lastIn i a := by
  simp only [lastIn, h.public.2.2.2.1]; rw [h.1]
theorem Shadow.termed (h : Shadow a a') {c c' y y'} (l : Like c c') : Shadow (termed a c y) (termed a' c' y') :=
  ⟨by simp only [Core.termed]; rw [h.1], h.2.1.late ⟨l.1, l.2, l.3, l.4, l.5, l.6⟩, h.2.2⟩
theorem ends_kin {y y' : Response G} (k : Kin y y') (n : ∀ m, y ≠ .sent m) (h : Shadow b b') :
    (ends b' y').1 = (ends b y).1 ∧ (ends b' y').2 = { b' with live := false } ∧ (∀ m, y' ≠ .sent m) ∧ (∀ z, (ends b y).1 ≠ .sealed z) ∧
      (ends b y).2 = { b with live := false } := by
  rcases k with ⟨rfl, rfl | ⟨j, rfl⟩⟩ | ⟨_, _, e, -⟩ | ⟨_, _, _, _, rfl, rfl⟩
  · exact ⟨rfl, rfl, nofun, nofun, rfl⟩
  · exact ⟨rfl, rfl, nofun, nofun, rfl⟩
  · exact (n _ e).elim
  · exact ⟨rfl, rfl, nofun, nofun, rfl⟩
theorem lastOf_mended (h : Shadow a a') {B : Books D} {y} (e : lastOf a.memory 0 = some y) (s : B.said.lookup (a.th, i) = some y.2.2.2) :
    lastOf (B.mended i a').memory 0 = lastOf a.memory 0 := by
  have told' {O Q γ : Type} {R : Q → Type} {c c' : Run G O O Q R γ} (l : Like c c')
      (e : c.log.head?.map (fun y => (y.1.echo, y.1.lists, y.1.spread, y.2)) = some y) :
      (told (some y.2.2.2) c').log.head?.map (fun y => (y.1.echo, y.1.lists, y.1.spread, y.2)) = some y := by
    have := l.5
    rcases u : c.log with _ | ⟨⟨s, d⟩, _⟩ <;> rcases u' : c'.log with _ | ⟨⟨s', d'⟩, _⟩ <;> simp_all [told]
    obtain rfl := this; rw [← e]
  have th : a'.th = a.th := by rw [h.1]
  rw [e]
  obtain ⟨-, ⟨sb, sp⟩, -⟩ := h
  obtain ⟨v, v'⟩ | ⟨c, c', v, v', lc⟩ := sp 0
  · obtain ⟨u, u'⟩ | ⟨c, c', u, u', lc, -⟩ := sb
    · simp [lastOf, u, v] at e
    · simp only [lastOf, u, v, if_true] at e
      simp only [lastOf, Books.mended, u', v', th, s, Option.map_none, Option.map_some, if_true]; exact told' lc e
  · simp only [lastOf, v] at e
    simp only [lastOf, Books.mended, v', th, s, Option.map_some, if_true]; exact told' lc e
theorem truly_plain {x : Input G V} {wd : Word G} {r h t s l o} (e : x = .reply r h t s l o) (n : ∀ z, wd ≠ .sealed z) : (truly i a b x wd : Act D _) = pure wd := by
  subst e; cases wd <;> first | rfl | exact (n _ rfl).elim
namespace Both
/-- On an open hash the true message is said, and the tags of honest senders are the same on both sides. -/
theorem Inv.opened (h : w.Inv m) (A : Apart w.s.seen) {j t x v} (a : w.At j t x v H) (ne : H ≠ []) (o : w.B.Whole .view v (taggers t (H.length + 1)))
    (g : w.B.Gave .view v j) : w.Spoke v j (w.word t x H) ∧ (j ∈ echoAt (w.A t x H).2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H).2 0) j ((w.word t x H).entry k)) ∈ w.B.made) := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨t', x', r, H', a', -, -, -, -, -, -, -, -, -, -, -, -, op⟩ := h.records.view v j f e
  obtain ⟨rfl, rfl, rfl⟩ := At.same A a a'
  exact op o
theorem Inv.made_iff (h : w.Inv m) (A : Apart w.s.seen) {t x v j e} (a : w.At i t x v H) (o : w.B.Whole .view v (taggers t (H.length + 1))) :
    (j, i, v, e) ∈ w.s.made ↔ (j, i, v, e) ∈ w.B.made := by
  refine ⟨fun u => (h.tags.mine _ _ _ _ u).elim id ?_, fun u => h.tags.theirs u⟩
  rintro ⟨t', x', H', a', ne, g, ec, rfl⟩
  obtain ⟨rfl, -, -, ln⟩ := Tied.across A a.2.2.2 a'.2.2.2
  have ln : H'.length = H.length := by simpa using (congrArg List.length ln).symm
  exact (h.opened A a' ne (ln ▸ o) g).2 ec i
/-- More tags on hashes where their makers have sent. -/
theorem Inv.remade (h : w.Inv m) {new} (u : ∀ y ∈ new, y ∈ w.s.made) : Inv { w with s := { w.s with made := new ++ w.s.made } } m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pd, pr⟩ := h
  exact ⟨{ st with }, { sl with },
    ⟨rc.1, rc.2, rc.3, rc.4⟩, ⟨fun j k v e c => tg.1 j k v e ((List.mem_append.1 c).elim (u _) id), fun _ c => List.mem_append_right _ (tg.2 c), tg.3, tg.4, tg.5,
      fun j t x v H a g c k => List.mem_append_right _ (tg.6 j t x v H a g c k)⟩, ⟨ph.1, ph.2, ph.3, ph.4⟩, ⟨rn.1, rn.2, rn.3, rn.4⟩, { pd with }, pr⟩
variable {new : Seen G} {x₀ : Command (types G V) ⊕ Order G V} {wd : Word G}
/-- A step of a process that waits in its batch: what the line of its party gives. -/
theorem Inv.stepped (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (ok : w.ProcOk i a a') (lv : a.live) (wt : a.waits) (A : Apart (new ++ w.s.seen)) :
    let w₀ := w.grown i p new (.step i run x₀ (wd, some (a.t, a.rid, a.age)) [])
    w₀.Aged i a.rid (a.age + 1) ∧ (w₀.Line i a.rid → ¬ w.B.Gave .failed a.rid i ∧
      ∀ v' t' x' H', w.B.Gave .view v' i → w₀.At i t' x' v' H' → x'.rid = a.rid → H'.length + 1 ≤ a.age) := by
  intro w₀
  obtain ⟨H, at', -, -, -, ag, em, sn, age, dp, -, gave, -⟩ := ok.waiting lv wt
  have ea : ages w₀.S.log i a.rid = a.age :: ages w.S.log i a.rid := by simp [w₀, grown, ages, Log.add]
  refine ⟨fun k u => ?_, fun ln => ?_⟩
  · rw [ea]; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (ag k u)) fun e => e ▸ .head _
  obtain ⟨fresh, old⟩ : a.age ∉ ages w.S.log i a.rid ∧ w.Line i a.rid := List.nodup_cons.1 (ea ▸ ln)
  have sub : w.s.seen ⊆ new ++ w.s.seen := List.subset_append_right ..
  refine ⟨fun g => ?_, fun v' t' x' H' g a₀ er => ?_⟩
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨t, x, v, H', -, -, -, -, -, -, -, -, ag', -, bd, -⟩ := h.records.fail _ _ f e
    by_cases c : a.age < H'.length + 2
    · exact fresh (ag' _ c)
    · have := bd old _ _ _ _ (gave fun e => by subst e; simp at age; omega) at' rfl
      omega
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
    obtain ⟨t, x, r, H₁, a₁, -, -, -, -, ag', -⟩ := h.records.view _ _ f e
    obtain ⟨rfl, rfl, rfl⟩ := Tied.same A (a₁.2.2.2.mono sub) a₀.2.2.2 (a₁.1.trans a₀.1.symm)
    by_contra c
    exact fresh (er ▸ ag' _ (by omega))
end Both
end MoulinHelped.Sealed.OnBytes.Core
