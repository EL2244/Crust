import MoulinCores.Proof.Engine.SimEnterQuiet

/-! # Entries that send terms: the state before and after -/
noncomputable section
namespace MoulinCores.Run.Enter
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {f : (F.setting C C').Func} {j : p.Party} {m n : ℕ} {rid : F.Dg} {B B' : (F.setting C C').Record} {o : F.Order}
  {T : Tab (ZV F C C')} {s : F.Home C C'} {c : F.Copy C C'} {W : Desk F.rings} {V : Vault p} {y : Name → p.Party → Vec 5 Fq}
  {r : MoulinCores.Request p}

/-- Signer `j` sends its terms in batch `n`. -/
structure Scene (N : Counts) (X : F.Rules C C') (key : Key) (s : F.Home C C') (f : (F.setting C C').Func) (c : F.Copy C C') (W : Desk F.rings)
    (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (T : Tab (ZV F C C')) (j : p.Party) (m n : ℕ) (rid : F.Dg) (B : (F.setting C C').Record)
    (o : F.Order) (r : MoulinCores.Request p) : Prop where
  (given : Given X) (rel : Rel N X key ((s, f), T) ((c, W, V, y), T)) (step : Step f j m rid o.sends B o) (program : o.program = .attempts)
  (signer : j ∈ p.signers o.crew) (at' : At s f c.name n o rid B) (request : s.desk.book.requests[n]? = some r)

theorem born_of_passed (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) {l n'} (u : s.desk.book.status l n' = .passed) :
    ∃ o rid B, At s f c.name n' o rid B ∧ Born B o := by
  obtain ⟨out, v⟩ := Option.isSome_iff_exists.1 ((R.names.results l n').1.2 u)
  obtain ⟨o', rid', B₀, z, e', w, -⟩ := R.names.batch _ _ ((R.names.results l n').2 out v).1
  exact ⟨_, _, _, e', (R.sound.first _ _ _ _ _ e'.2.2.1 e'.2.2.2 w).1.born⟩
theorem listed_finite (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) : (listed s.toFront).Finite := by
  refine ((Set.finite_Iio s.orders.length).prod (Set.finite_Iio F.most)).subset ?_
  rintro ⟨n, a⟩ ⟨o, e, -, u⟩
  obtain ⟨rid, B, A⟩ := R.names.named n o e
  obtain ⟨o', x, z, -⟩ := R.sound.request rid B A.2.2.1
  obtain rfl := Sum.inl.inj (A.2.2.2.symm.trans x)
  exact ⟨(List.getElem?_eq_some_iff.1 e).1, lt_of_lt_of_le u z⟩

namespace Scene
variable (H : Scene N X key s f c W V y T j m n rid B o r)
include H
theorem shape : r.program = .attempts ∧ r.crew = o.crew ∧ r.size = o.size ∧ o.size ≤ F.most ∧ B.Joined ∧ j ∉ C ∧ ¬ (B.given j o.sends).isSome ∧
    B.req.prog = o.program' (X.layout o) := by
  obtain ⟨a, b, d, -⟩ := H.rel.names.request n o r H.at'.1 H.request
  obtain ⟨-, -, jn, gv, jc, -, sz, rq⟩ := H.step.facts H.rel.sound
  exact ⟨a.trans H.program, b, d, sz, jn, jc, by rw [gv]; omega, by rw [rq]; rfl⟩
theorem has {a : F.Index} : o.Has .attempts a ↔ a.val < r.size := by rw [H.shape.2.2.1]; exact and_iff_right H.program
theorem new {a : F.Index} (ha : o.Has .attempts a) (b) : o.New a b ↔ r.carried a b = none := by
  obtain ⟨u, v⟩ := ((H.rel.names.request n o r H.at'.1 H.request).2.2.2 a ha).2 b
  refine ⟨fun e => u e.2, fun e => ⟨ha, by_contra fun z => ?_⟩⟩
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 z
  obtain ⟨_, -, w⟩ := v z hz
  rw [e] at w; cases w
theorem born : Born B o ↔ ¬ Unsent B o := ⟨fun b => b.2 H.program, fun b => ⟨H.shape.2.2.2.2.1, fun _ => b⟩⟩
theorem same {o' rid' B₀} (e : At s f c.name n o' rid' B₀) : o' = o ∧ rid' = rid ∧ B₀ = B := e.unique H.at'
theorem other {n' o' rid' B₀} (e : At s f c.name n' o' rid' B₀) (ne : rid' ≠ rid) : n' ≠ n := by rintro rfl; exact ne (H.same e).2.1
theorem entered {a l} (ha : a < r.size) : l ∈ W.book.entered (n, a) ↔ l ∈ p.signers o.crew ∧ (B.given l o.sends).isSome := by
  rw [H.rel.desks.entered]
  refine ⟨?_, fun e => ⟨_, _, _, H.at', H.program, H.shape.2.2.1 ▸ ha, e⟩⟩
  rintro ⟨o', rid', B₀, e, -, -, u⟩
  obtain ⟨rfl, -, rfl⟩ := H.same e; exact u
theorem status {l} (hl : l ∈ p.signers o.crew \ C) : s.desk.book.status l n ≠ .idle := by
  obtain ⟨-, -, -, -, jn, -, -, hq⟩ := H.shape
  refine (H.rel.names.status.1 _ _ _ _ H.at' l).2 ⟨(mem_sdiff.1 hl).1, jn l ?_ (mem_sdiff.1 hl).2⟩
  rw [hq]; exact (H.given.frame.roles o.crew).1 (mem_sdiff.1 hl).1
theorem ready : Ready C N n j r (Unsent B o) (W, V, y) := by
  obtain ⟨pr, cr, sz, le, jn, jc, ng, hq⟩ := H.shape
  have R := H.rel; have bk : W.book = graft s.desk.book W.book := R.desks.book
  have mj : j ∈ p.signers o.crew \ C := mem_sdiff.2 ⟨H.signer, jc⟩
  refine ⟨?_, by rw [bk]; exact H.request, pr, sz ▸ le, fun l hl => by rw [bk]; exact H.status (cr ▸ hl), cr ▸ mj, fun a ha b z e => ?_,
    fun a ha => ?_, fun u => ?_, fun u a ha => ?_⟩
  · rw [bk, graft_key]
    refine Option.ne_none_iff_exists'.1 fun e => ?_
    have := H.at'.1; rw [R.names.key.2.2 e] at this; cases this
  · obtain ⟨u, r', v, w, -⟩ := R.names.carried j n r (.block (z, b)) H.request (H.status mj) ⟨pr, a, ha, .inr ⟨b, z, e, rfl⟩⟩
    obtain ⟨o', rid', B₀, A, bo⟩ := born_of_passed R u
    exact ⟨fun e => unpassed R H.step H.at' (e ▸ show s.desk.book.status j z.1 = _ from u), (R.desks.made _).2 ⟨_, _, _, r', A, bo, v, w⟩⟩
  · have : j ∉ W.book.entered (n, a) := fun e => ng ((H.entered ha).1 e).2
    exact ⟨this, (R.secrets.noise _ _).trans (if_neg this)⟩
  · have nb {o' rid' B₀} (e : At s f c.name n o' rid' B₀) (b : Born B₀ o') : False := by
      obtain ⟨rfl, -, rfl⟩ := H.same e; exact H.born.1 b u
    have ns (a) : (n, a) ∉ W.book.started := fun e => let ⟨_, _, _, e, b, _⟩ := (R.desks.started _).1 e; nb e b
    have sub : W.book.started ⊆ listed s.toFront := fun a e => let ⟨o', _, _, e, _, z⟩ := (R.desks.started _).1 e; ⟨o', e.1, z⟩
    have fin := listed_finite R
    refine ⟨fun a b e => let ⟨_, _, _, _, e, b, _⟩ := (R.desks.made _).1 e; nb e b, fun a => ⟨ns a, eq_empty_of_forall_notMem fun l e => ?_⟩,
      R.desks.tries, fin.subset sub, ?_⟩
    · obtain ⟨o', rid', B₀, e, -, -, v, w⟩ := (R.desks.entered _ _).1 e
      obtain ⟨rfl, -, rfl⟩ := H.same e
      rw [u l v] at w; cases w
    · have im : ((n, ·) '' Set.Iio r.size).ncard = r.size := by
        rw [Set.ncard_image_of_injective _ (Prod.mk_right_injective n), Set.ncard_eq_toFinset_card']; simp
      have sub' : (n, ·) '' Set.Iio r.size ⊆ listed s.toFront := by rintro _ ⟨a, ha, rfl⟩; exact ⟨o, H.at'.1, H.program, sz ▸ ha⟩
      have := Set.ncard_le_ncard (Set.union_subset sub sub') fin
      rw [Set.ncard_union_eq (Set.disjoint_right.2 (by rintro _ ⟨a, -, rfl⟩; exact ns a)) (fin.subset sub) (fin.subset sub'), im] at this
      have t₁ : W.book.tries = W.book.started.ncard := R.desks.tries
      have t₂ : s.desk.book.tries = (listed s.toFront).ncard ∧ s.desk.book.tries ≤ N.tries := R.names.tries
      show W.book.tries + r.size ≤ N.tries
      omega
  · have bo := H.born.2 u
    have lt : a < F.most := by omega
    obtain ⟨u₁, -, u₂, -⟩ := R.secrets.tries n o rid B r ⟨a, lt⟩ H.at' bo (H.has.2 ha) H.request
    refine ⟨fun b e => (R.desks.made _).2 ⟨_, _, _, r, H.at', bo, H.request, a, ha, ?_⟩,
      (R.desks.started _).2 ⟨_, _, _, H.at', bo, H.program, sz ▸ ha⟩, by rw [planOf, cr]; exact u₁, u₂⟩
    simp only [pr]; exact ⟨b, e, rfl⟩
end Scene

end MoulinCores.Run.Enter
