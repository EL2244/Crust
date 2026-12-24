import MoulinMajority.Sealed.OnBytes.Proof.CoreSealing
import MoulinMajority.Sealed.OnBytes.Proof.CoreReplyTake
import MoulinMajority.Sealed.OnBytes.Proof.CorePlain
import MoulinMajority.Sealed.OnBytes.Proof.CoreSignA
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ} {a a' b b' : Proc G} {H : Hist G}

theorem ages_mark (L : Log (layered D)) (x y t rid n) : ages (L.add (.step i run x (y, some (t, rid, n)) [])) i rid = n :: ages L i rid := by
  simp [ages, Log.add]
theorem Shadow.aged (h : Shadow a a') (h' : Shadow b b') : Shadow (aged a b) (aged a' b') ∧ stamp a' b' = stamp a b := by
  have d := h'.public.1
  have e : a'.age = a.age := by rw [h.1]
  refine ⟨⟨?_, h'.2⟩, ?_⟩
  · simp only [Core.aged, d, e]; rw [h'.1]
  · simp only [stamp, d, e]; rw [h'.1]
theorem Shadow.took (h : Shadow a a') {th r μ μ'} (s : Shade μ μ') : Shadow (took' a th r μ) (took' a' th r μ') := ⟨by simp only [took']; rw [h.1], s⟩
theorem Shadow.live (h : Shadow a a') (c : Bool) : Shadow { a with live := c } { a' with live := c } := ⟨by rw [h.1], h.2⟩
theorem Shadow.last (h : Shadow a a') : lastIn i a' = lastIn i a := by
  simp only [lastIn, h.public.2.2.2.1]; rw [h.1]
theorem ends_kin {y y' : Response G} (k : Kin y y') (n : ∀ m, y ≠ .sent m) (h : Shadow b b') :
    (ends b' y').1 = (ends b y).1 ∧ Shadow (ends b y).2 (ends b' y').2 ∧ (∀ m, y' ≠ .sent m) ∧ (∀ z, (ends b y).1 ≠ .sealed z) ∧
      ((ends b y).2 = { b with live := false } ∨ (ends b y).2 = b ∧ ready b.memory) := by
  have rd := h.public.2.2.1
  rcases k with ⟨rfl, rfl | ⟨j, rfl⟩⟩ | ⟨_, _, e, -⟩ | ⟨_, _, _, _, rfl, rfl⟩
  · simp only [ends, rd]; split_ifs with c
    exacts [⟨rfl, h, nofun, nofun, .inr ⟨rfl, c⟩⟩, ⟨rfl, h.live _, nofun, nofun, .inl rfl⟩]
  · exact ⟨rfl, h.live _, nofun, nofun, .inl rfl⟩
  · exact (n _ e).elim
  · simp only [ends, rd]; split_ifs with c
    exacts [⟨rfl, h, nofun, nofun, .inr ⟨rfl, c⟩⟩, ⟨rfl, h.live _, nofun, nofun, .inl rfl⟩]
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
  obtain ⟨-, sb, sp⟩ := h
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
    (g : w.B.Gave .view v j) : w.Spoke v j (w.msg t x H) ∧ (j ∈ echoOf (w.A t x H).2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H).2 0) j ((w.msg t x H).entry k)) ∈ w.B.made) := by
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
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := h
  exact ⟨⟨st.1, st.2, st.3, st.4, st.5, st.6, st.7, st.8, st.9, st.10, st.11, st.12, st.13⟩, ⟨sl.1, sl.2, sl.3, sl.4, sl.5, sl.6, sl.7, sl.8⟩,
    ⟨rc.1, rc.2, rc.3, rc.4⟩, ⟨fun j k v e c => tg.1 j k v e ((List.mem_append.1 c).elim (u _) id), fun _ c => List.mem_append_right _ (tg.2 c), tg.3, tg.4, tg.5,
      fun j t x v H a g c k => List.mem_append_right _ (tg.6 j t x v H a g c k)⟩, ⟨ph.1, ph.2, ph.3, ph.4⟩, ⟨rn.1, rn.2, rn.3, rn.4⟩, pr⟩
variable {new : Seen G} {x₀ : Command (types G V) ⊕ Order G V} {wd : Word G}
/-- A step of a process that waits in its batch: what the line of its party gives. -/
theorem Inv.stepped (h : w.Inv m) (hl : (w.S.desk i).procs p = some a) (ok : w.ProcOk i a a') (lv : a.live) (wt : a.waits) (A : Apart (new ++ w.s.seen)) :
    let w₀ := w.grown i p new (.step i run x₀ (wd, some (a.t, a.rid, a.age)) [])
    w₀.Aged i a.rid (a.age + 1) ∧ (w₀.Line i a.rid → (∀ v₀ t x th H b ts msg, w₀.At i t x th H → (w₀.A t x H).2.phases 0 = some b →
        (.inl (.opening th ts msg), v₀) ∈ w₀.s.seen → (w.B.said.lookup (v₀, i)).isSome → x.rid = a.rid → a.age < w.opened (v₀, i)) ∧
      ¬ w.B.Gave .failed a.rid i ∧ ∀ v' t' x' H', w.B.Gave .view v' i → w₀.At i t' x' v' H' → x'.rid = a.rid → H'.length + 1 ≤ a.age) := by
  intro w₀
  obtain ⟨H, at', -, -, -, ag, em, sn, age, dp, -, gave, -⟩ := ok.waiting lv wt
  have ea : ages w₀.S.log i a.rid = a.age :: ages w.S.log i a.rid := ages_mark ..
  refine ⟨fun k u => ?_, fun ln => ?_⟩
  · rw [ea]; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (ag k u)) fun e => e ▸ .head _
  obtain ⟨fresh, old⟩ : a.age ∉ ages w.S.log i a.rid ∧ w.Line i a.rid := List.nodup_cons.1 (ea ▸ ln)
  have sub : w.s.seen ⊆ new ++ w.s.seen := List.subset_append_right ..
  refine ⟨fun v₀ t x th H' b ts msg a₀ _ o s er => ?_, fun g => ?_, fun v' t' x' H' g a₀ er => ?_⟩
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
    rcases h.tags.true v₀ i y u with ⟨t₀, x₁, H₀, a₁, -⟩ | ⟨v₁, t₀, x₁, th₀, H₀, b₁, ts₀, m₀, X, bg, -, ld, -⟩
    · exact (Led.ne_tied A o .first (a₁.2.2.2.mono sub)).elim
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A (sub bg.2.2.2.2.2.2) o (ld.mono sub) .first
    obtain ⟨rfl, rfl, rfl⟩ := Tied.same A (bg.1.2.2.2.mono sub) a₀.2.2.2 (bg.1.1.trans a₀.1.symm)
    obtain ⟨-, -, -, -, -, -, ag', ln'⟩ := h.phases.opened _ _ _ _ _ _ _ _ _ bg s
    rw [er] at ag' ln'
    by_contra c
    rcases (not_lt.1 c).lt_or_eq with c | c
    · have := ((ln' old).1 p a hl lv (by omega) rfl c).2.1
      rw [em] at this; exact (Core.Sent.stage (x := a.sown i) ok.2.1 sn).2.2.2.1 this
    · exact fresh (ag' _ (by omega))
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
end MoulinMajority.Sealed.OnBytes.Core
