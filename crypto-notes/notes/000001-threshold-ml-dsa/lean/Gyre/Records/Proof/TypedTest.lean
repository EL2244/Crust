import Gyre.Records.Proof.TypedTestTools
/-! # The move test -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

theorem mirrors_test (F : Fine Γ z z' enc enc₀) (n D h w σ an) : Mirrors mat Γ H E g z z' enc enc₀ (.test n D h w σ an) := by
  rintro s ⟨b, r₀⟩ d₀ t b₀ h₀
  refine enter h₀ trivial fun x y f B M₀ sp A₀ => ?_
  replace A₀ : Here g z r₀ s d₀ t n x y f B M₀ sp := A₀
  have hseen : y.script.isSome = x.seen.isSome := by rcases A₀.joined.seen with ⟨e, e'⟩ | ⟨_, _, e, e', -⟩ <;> simp [e, e']
  simp only [step, act, Move.proc, status, A₀.twins.same.2.2.2.2.2.2.2, hseen]
  split_ifs with idle
  · exact Coupled.pure (.inr ⟨rfl, h₀⟩)
  have hd := fun D h σ an => drive_joined (enc₀ := enc₀) (Γ := Γ) (H := H) (E := E) (mv := .test n D h σ an) A₀.hy A₀.members.1
  simp only [Records.step, Records.Move.proc, A₀.twins.same.2.2.2.2.2.2.2, hseen, idle, if_false] at hd
  rcases x with ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩
  rcases y with ⟨j', job', slot', spare', members, out', coins', own', mine', objected', keys', points', script, halted', said'⟩
  rcases f with ⟨fj, fduty, hello, fb, fo, fV, fa⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : spare = spare' ∧ out = out' ∧ coins = coins' ∧ mine = mine' ∧ objected = objected' ∧
      keys = keys' ∧ points = points' ∧ halted = halted' := by
    obtain ⟨a, b, c, d, e, f, g, h⟩ := A₀.twins.same; exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm, g.symm, h.symm⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : j = j' ∧ slot = slot' ∧ seen = none ∧ script = none := ⟨A₀.twins.party.1.symm, A₀.twins.party.2.symm,
    by simpa using (not_or.1 idle).2, by simpa [(not_or.1 idle).2] using hseen⟩
  obtain ⟨rfl, rfl, rfl⟩ : j = fj ∧ duty = fduty ∧ own.map (·.1) = fo := by
    obtain ⟨a, b, -, -, e, -⟩ := A₀.twins.face; exact ⟨a.symm, b.symm, e.symm⟩
  have hc : job'.com = duty.who.com := A₀.twins.com
  have hek : job'.record.keys j = duty.who.keys j := congrFun A₀.twins.keys j
  have cok : job'.com.Ok := hc ▸ A₀.twins.member.2.1
  have hn := (List.getElem?_eq_some_iff.1 A₀.hy).1
  have hrows : duty.rows B.M = Records.Batch.rows (job', M₀) := (rows_eq (a := (job', M₀)) F.blind A₀.twins.duty A₀.joined.listed).symm
  unfold test
  simp only [hrows, ← hc]
  rw [law1_map, LawfulMonad.bind_assoc]
  refine public_bind F h₀ (calm_signed ..) fun sg r₁ d₁ e₁ nb₁ L₁ h₁ hf₁ => ?_
  by_cases q : sg
  swap
  · simp only [q, not_false_eq_true, if_true, LawfulMonad.pure_bind]
    rw [set_same A₀.hx]; exact alike_pure fun _ => ⟨rfl, h₁⟩
  simp only [q, not_true, if_false, LawfulMonad.bind_assoc]
  have sgd := signed_post F h₀.good (eq_true q ▸ e₁) nb₁
  have honest : ∀ i ∉ p.C, ∀ k ∈ h i, (∀ e, job'.com.f < e.val → k.sums e = 0) → ∃ u, r₁.1.wires B.sid i k.digests = some u ∧ Fairly g z s.seeds r₁.1 (job', M₀) i u ∧
      (i, enc₀ (.head (job', M₀) ⟨u, coefficients job'.com M₀ i k.sums, g.1 (.deal (job', M₀) i u)⟩)) ∈ b₀.signed := fun i hi k hk cut => by
    obtain ⟨v, l, _, pk⟩ := sgd i k hk
    obtain ⟨sid, k', a, u, l', q₁, q₂, q₃, q₄, q₅⟩ := h₁.books.honest F.inj hi pk
    obtain ⟨rfl, -, e⟩ := Node.head.inj (l.eq h₁.good.wf l')
    rw [L₁.grows.batch A₀.joined.batch] at q₁; cases q₁
    obtain rfl := head_inj (c := job'.com) cut q₄ (by rw [← e, hc])
    exact ⟨u, q₂, q₃, q₅⟩
  refine public_bind F h₁ (calm_opened ..) fun ⟨ok, γ⟩ r d e₂ nb L₂ hr hf₂ => ?_
  have A := A₀.mono (L₁.trans L₂) (hf₂.trans hf₁)
  have T := A.twins
  have J := A.joined
  dsimp only
  by_cases pass : ok ∧ h j = own.map (·.1)
  swap
  · simp only [pass, not_false_eq_true, if_true, LawfulMonad.pure_bind]
    rw [law2_moved (by rw [hd, lawR, lawWith_map, ← lawR, lawR_halt, PMF.pure_map])]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    have := hr.set (T.tested T.objected T.keyed points true) A.share
    rwa [set_same A.hf] at this
  simp only [pass, and_self, not_true, if_false, LawfulMonad.bind_assoc]
  obtain ⟨⟨hD, hT, hall⟩, hw⟩ := opened_post (a := (job', M₀)) F h₁.good T.honest (L₁.grows.listing A₀.joined.listing) A₀.joined.some
    (fun i hi k hk cut => by obtain ⟨u, q, -⟩ := honest i hi k hk cut; rw [q]; rfl) (eq_true pass.1 ▸ e₂) nb
  have form : ∀ i, ∀ k ∈ h i, k.digests.length = (roll job'.com M₀).length ∧ ∀ e, job'.com.f < e.val → k.sums e = 0 := fun i k hk => by
    have := hall i
    rw [Option.mem_def.1 hk] at this
    exact this.2.2.2.symm
  have dealt : ∀ i, ((h i).isSome ↔ i ∈ D) ∧ ((h i).isSome → i ∈ job'.com.members) ∧ ((w i).isSome → i ∈ duty.who.com.members) := fun i => by
    have := hall i
    rcases e : h i with _ | k <;> rw [e] at this
    · simp [this.1, this.2]
    · exact ⟨by simp [this.1], fun _ => J.within.1 i this.2.1, fun _ => hc ▸ J.within.1 i this.2.1⟩
  have pair := fun i u (e : w i = some u) => T.pair rfl J.batch ((dealt i).2.2 (by rw [e]; rfl)) T.member.1
  replace honest := fun i hi k hk => (honest i hi k hk (form i k hk).2).imp fun _ q => And.intro (L₂.grows.wires q.1) q.2
  have vc : ∀ i, ∀ k ∈ h i, job'.com.cut (coefficients job'.com M₀ i k.sums) = coefficients job'.com M₀ i k.sums ∧
      values job'.com M₀ i (coefficients job'.com M₀ i k.sums) = k.sums := fun i k hk =>
    coefficients_spec cok J.within.1 ((show job'.com.f + 1 ≤ job'.com.T by have := cok.2.1; omega).trans J.within.2) (form i k hk).2
  obtain ⟨h₂, w₂, u₂, o₁, o₂, o₃, -⟩ := J.own
  dsimp only at o₁ o₂ o₃
  subst o₁ o₂
  generalize hρ : Records.Batch.rows (job', M₀) = ρ at hw ⊢
  have tr : ∀ i, ∀ k ∈ h i, ∃ u, r.1.heads B.sid (job', M₀) h γ i = some ⟨u, coefficients job'.com M₀ i k.sums, g.1 (.deal (job', M₀) i u)⟩ ∧
      r.1.wires B.sid i k.digests = some u ∧ u j = (w i).map (asWire B ρ i j) := fun i k hk => by
    obtain ⟨u, a, b, c⟩ := hw i k hk
    exact ⟨u, by rw [Core.heads, Option.mem_def.1 hk, Option.bind_some, a, b]; rfl, a, c⟩
  obtain ⟨K, hK⟩ : ∃ K : Party p → Option Key, ∀ i, K i = (w i).bind fun u => unmasked g z ⟨j, duty, slot, s1, nonce, spare, batch, out,
    coins, some (h₂, w₂), mine, objected, keys, points, none, halted, said, approved⟩ (job', M₀) i (asWire B ρ i j u) (an i) := ⟨_, fun _ => rfl⟩
  have keyed : ∀ l, (K l).isSome → l ∈ duty.who.com.members := fun l q => (dealt l).2.2 (by
    rw [hK] at q; exact Option.isSome_of_isSome_bind q)
  obtain ⟨L, hL'⟩ : ∃ L : Finset (Party p), ∀ i, i ∈ L ↔
      K i = none ∧ (w i).isSome ∧ (j, i) ∉ B.objections ∧ ¬ (i ∈ objected ∧ (an i).isSome) :=
    ⟨univ.filter _, fun i => mem_filter.trans (and_iff_right (mem_univ i))⟩
  have keyL : ∀ inst, @Finset.filter (Party p) (fun i => K i = none ∧ (w i).isSome ∧ (j, i) ∉ B.objections ∧
      ¬ (i ∈ objected ∧ (an i).isSome)) inst univ = L := fun _ => Finset.ext fun i => by rw [hL', mem_filter]; simp only [mem_univ, true_and]
  rw [law1_step (o := true) (.each fun _ => .elim (.pure _) fun _ => calm_unmask ..),
    ev_each b (v := K) fun i => by rw [hK]; rcases e : w i with _ | u; exacts [rfl, ev_unmask (pair i u e) ..]]
  simp only [keyL]
  have hLC : ∀ i ∈ L, i ∈ p.C := fun i hi => by
    by_contra hc
    obtain ⟨a, hu, -⟩ := (hL' i).1 hi
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hu
    have := hall i
    rcases e : h i with _ | k <;> rw [e] at this
    · rw [this.2] at hu; cases hu
    · obtain ⟨v, -, q₁, q₂⟩ := tr i k e
      obtain ⟨v', q₃, q₄, -⟩ := honest i hc k e
      cases q₁.symm.trans q₃
      rw [hK, hu] at a
      obtain ⟨_, hs⟩ := T.member.2.2.2.2.1
      exact unmasked_fair h₁.good.wf h₁.once.1 hs (L₁.grows.purpose A₀.twins.duty.who.1) T.honest (fun q => hc (T.objected i q)) q₄
        (by rw [q₂, hu]; rfl) a
  obtain ⟨pts, hp⟩ : ∃ pts : Party p → Rows p Fq, ∀ i, pts i = match K i, (w i).map (asWire B ρ i j) with
    | some k, some u => spread ρ (g.1 (.stream k (job', M₀) i j)) + u.item | _, _ => if i = j then mine else 0 := ⟨_, fun _ => rfl⟩
  rw [law2_bind, law2_get, PMF.pure_bind]
  simp only [hr.core, J.batch]
  have real := lawR_test (g := g) (z := z) (enc₀ := enc₀) (b₀ := b₀) (D := D) (hs := r.1.heads B.sid (job', M₀) h γ) (an := an)
    (w := fun i => (w i).map (asWire B ρ i j)) (K := K) (L := L) (pts := pts) (a := (job', M₀)) (T.party.1 ▸ T.honest) hek (fun i => by
      have := hall i
      rcases e : h i with _ | k <;> rw [e] at this
      · simp [Core.heads, e, this.2]
      · obtain ⟨v, q₀, -, q₂⟩ := tr i k e; rw [q₀]; exact q₂)
    (fun i k hk => by
      obtain ⟨k', e, -⟩ := Option.bind_eq_some_iff.1 hk
      obtain ⟨v, q₀, q₁, -⟩ := tr i k' e
      rw [q₀] at hk; cases hk
      exact ⟨hr.books.passes fun hi => by obtain ⟨v', q₃, -, q₅⟩ := honest i hi k' e; cases q₁.symm.trans q₃; exact q₅, rfl⟩)
    ⟨hD, hT, by obtain ⟨v, q₀, q₁, -⟩ := tr j h₂ pass.2; cases q₁.symm.trans o₃; exact q₀, fun i => by
      have := hall i
      rcases e : h i with _ | k <;> rw [e] at this
      · simpa [Core.heads, e] using this.1
      · obtain ⟨v, q₀, -⟩ := tr i k e; rw [q₀]
        simpa using ⟨this.1, this.2.1, by simpa using this.2.2.1, (vc i k e).1⟩⟩
    (fun i => by rw [hK]; rcases w i with _ | u; exacts [rfl, (evR_unmask T ..).symm])
    (fun i => by
      rw [hL']
      rcases w i with _ | u
      · simp
      · simp only [Option.isSome_some, true_and, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', asWire, decide_eq_true_eq]
        rfl) (hρ ▸ hp)
  have moved := fun o y' b₁ (e : lawR g z (Records.test enc₀ _ (job', M₀) D (r.1.heads B.sid (job', M₀) h γ) (fun _ => some ()) an) b₀ =
      .pure ((o, y'), b₁)) => show lawR g z (Records.drive enc₀ Γ H E (.test n D (r.1.heads B.sid (job', M₀) h γ) (fun _ => some ()) an) t) b₀ =
      .pure ((o, { t with procs := t.procs.set n y' }), b₁) by
      erw [hd]; rw [lawR, lawWith_map, ← lawR]; erw [e]; exact PMF.pure_map _ _
  by_cases late : L.Nonempty
  · rw [if_pos late] at real
    have hiff : ∀ i, (if i ∈ L then some () else none : Option π.bare.sig.Sig).isSome = true ↔ i ∈ L := fun i => by
      by_cases q : i ∈ L
      · rw [if_pos q]; exact ⟨fun _ => q, fun _ => rfl⟩
      · rw [if_neg q]; exact ⟨fun h => absurd h (by simp), fun h => absurd h q⟩
    erw [law2_moved (moved _ _ _ real)]
    simp only [late, if_true, hiff, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    have B₀ := hr.books
    have h' := (hr.rebook (a := b) (a' := d.book) (a₀ := { b₀ with signed := added j p.N (· ∈ L) (fun i => enc₀ (.objection (duty.who.keys j) i)) b₀.signed })
      ⟨B₀.1, B₀.2, B₀.3, B₀.4, fun y hy => (B₀.texts y hy).imp fun _ q =>
        ⟨q.1, q.2.mono (.refl _) (fun _ q => mem_added.2 (.inl q)) (fun _ q => q) List.prefix_rfl⟩⟩).set
      (T.tested (ob := objected ∪ L) (fun i hi => (mem_union.1 hi).elim (T.objected i) (hLC i)) T.keyed points halted) A.share
    rw [set_same A.hf] at h'
    refine objections_bind F T.honest duty.who.vk (· ∈ L) (fun i hi => (T.seated i ((dealt i).2.2 ((hL' i).1 hi).2.1)).2 (hLC i hi)) h'
      fun σ' b' r' d' _ h'' _ => ?_
    rw [law2_bind, law2_status (List.getElem?_set_self hn), PMF.pure_bind]
    exact alike_pure fun _ => ⟨rfl, h''⟩
  rw [if_neg late] at real
  have cond : (∀ i ∈ D, ((K i).isSome ∨ i = j) ∧ ∀ k ∈ r.1.heads B.sid (job', M₀) h γ i, ∑ e, job'.com.point j ^ e.val • k.sigma e = total k.gamma (pts i)) ↔
      ∀ i ∈ D, ((K i).isSome ∨ i = j) ∧ ∀ k ∈ h i, ∑ e, job'.com.point j ^ e.val • coefficients job'.com (listed B.M) i k.sums e = total (γ i) (pts i) :=
    forall₂_congr fun i _ => and_congr_right fun _ => by
      rcases e : h i with _ | k
      · simp [Core.heads, e]
      · obtain ⟨u, a, -⟩ := hw i k e; simp [Core.heads, e, a, coefficients_congr J.some]
  simp only [cond] at real
  erw [law2_moved (moved _ _ _ real)]
  simp only [late, if_false, LawfulMonad.bind_assoc]
  rw [law1_step (o := false) (.each fun i => by split; exacts [.map _ calm_ask, .pure _]), ev_each b (v := pts) fun i => by
      rw [hp]
      rcases K i with _ | k <;> rcases e : w i with _ | u <;> try rfl
      exact (ev_map b _ _ _).trans (by erw [ev_quiet, val_stream (pair i u e)]; rfl)]
  have nil : (each p.N fun i => if (none : Option π.bare.sig.Sig).isSome then
      signOn enc j .objection (.objection (duty.who.keys j) (duty.who.vk i)) else pure none : Code p π _) =
      pure fun _ => none := (congrArg (each p.N) (funext fun _ => if_neg (by simp))).trans (each_pure _)
  erw [nil]
  rw [law2_bind, show law2 Γ H E g z enc₀ (own z' mat Γ H E (pure fun _ : Party p => (none : Option π.sig.Sig))) d = fun w => .pure ((fun _ => none, d), w) from rfl,
    PMF.pure_bind, law2_bind, law2_status (List.getElem?_set_self hn), PMF.pure_bind]
  dsimp only
  by_cases fit : ∀ i ∈ D, ((K i).isSome ∨ i = j) ∧ ∀ k ∈ h i,
      ∑ e, job'.com.point j ^ e.val • coefficients job'.com (listed B.M) i k.sums e = total (γ i) (pts i)
  swap
  · simp only [fit, if_false, Option.isSome_none, Bool.false_eq_true, LawfulMonad.pure_bind]
    refine alike_pure fun _ => ⟨rfl, ?_⟩
    have := hr.set (T.tested T.objected keyed points true) A.share
    rwa [set_same A.hf] at this
  simp only [if_pos fit, Option.isSome_some, if_true, LawfulMonad.bind_assoc]
  obtain ⟨X, hX⟩ : ∃ X : Option Digest → Node p π, X = fun m => .first B.sid (numbers job'.com D) (lines job'.com h m) := ⟨_, rfl⟩
  have eX := fun m => (congrFun hX m).symm
  simp only [eX]
  have fin : ∀ m r₃ d₃, Later r r₃ → Rel mat Γ H E g z enc enc₀ s (b, r₃) d₃ t b₀ → d₃.faces = d.faces →
      m.isSome = job'.name.isSome → (∀ l ∈ job'.name, ∃ v ∈ m, r₃.1.get v = some (.matrix (mat l.bare.key.1 l.bare.key.2))) →
      ¬ (r₃.next z.public mat Γ H E g (.hash (X m))).2.bad → Rel mat Γ H E g z enc enc₀
        { s with procs := s.procs.set n ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, some (h₂, w₂), mine, objected, K, pts,
          some ⟨D, [], g.2 (.hash (X m))⟩, halted, said, approved⟩ } (b, r₃.next z.public mat Γ H E g (.hash (X m)))
        { d₃ with
          core := (r₃.next z.public mat Γ H E g (.hash (X m))).1
          faces := d₃.faces.set n ⟨j, duty, hello, fb, some h₂, g.2 (.hash (X m)), fa⟩ }
        { t with procs := t.procs.set n ⟨j, job', slot, spare, members, out, coins,
          some ⟨u₂, coefficients job'.com M₀ j h₂.sums, g.1 (.deal (job', M₀) j u₂)⟩, mine, objected, K, pts,
          some ⟨D, r.1.heads B.sid (job', M₀) h γ, []⟩, halted, said'⟩ } b₀ := fun m r₃ d₃ L₃ h₃ _ hm' hm nb₄ => by
    have L₄ := next_later (pub := z.public) (mat := mat) (Γ := Γ) (H := H) (E := E) (g := g) F.keeps r₃ (.hash (X m))
    have L' := L₃.trans L₄
    have h₄ := h₃.hash F _ nb₄
    have sub : D ⊆ job'.com.members := fun i q => (dealt i).2.1 ((dealt i).1.2 q)
    have e := get_first (γ := γ) h₄.good (parse_lines (L'.grows.batch J.batch) cok sub (fun i => (dealt i).1) form hm')
      (fun i k hk => (hw i k hk).imp fun _ q => ⟨L'.grows.wires q.1, q.2.1⟩) (fun i k hk => (vc i k hk).2)
      (fun l q => (hm l q).imp fun _ q => ⟨q.1, L₄.grows.get _ _ q.2⟩) (by rw [eX]; exact hash_logged F h₃.good _ nb₄)
    rw [setOf_numbers cok sub, heads_mono L'.grows fun i k hk => by obtain ⟨u, q, -⟩ := hw i k hk; rw [q]; rfl] at e
    have T₂ := (T.mono L').tested T.objected keyed pts halted
    have J₂ := J.mono L'.grows
    refine h₄.set ⟨T₂.1, T₂.2, T₂.duty, T₂.member, T₂.nonce, T₂.face, T₂.same, T₂.objected, T₂.approved, fun q => ?_, fun B' q => ?_,
      T₂.seated, T₂.keyed⟩ A.share
    · rw [show batch = _ from A.batch] at q; cases q
    · cases A.batch.symm.trans q
      exact ⟨_, J₂.listing, J₂.job, J₂.members, J₂.listed, J₂.within, J₂.own, .inr ⟨_, _, rfl, rfl, e, rfl, rfl, rfl, fun W' m q => by
        simpa [Script.push] using congrArg Script.rest q⟩, J₂.said⟩
  have last : ∀ m r₃ d₃, d₃.core = r₃.1 → Books g z enc enc₀ s.seeds s.approved r₃ b d₃.book b₀ → ∀ (φ : Digest → Sent p π × Proc p π) (f' : Digest → Face p π) t',
      (¬ (r₃.next z.public mat Γ H E g (.hash (X m))).2.bad → (φ (g.2 (.hash (X m)))).1 = { sigs := fun _ => none } ∧
        Rel mat Γ H E g z enc enc₀ { s with procs := s.procs.set n (φ (g.2 (.hash (X m)))).2 }
          (b, r₃.next z.public mat Γ H E g (.hash (X m)))
          { d₃ with
            core := (r₃.next z.public mat Γ H E g (.hash (X m))).1
            faces := d₃.faces.set n (f' (g.2 (.hash (X m)))) } t' b₀) →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z ((φ <$> hash (X m)) >>= fun a =>
        pure (a.1, { s with procs := s.procs.set n a.2 })) (b, r₃)) (law2 Γ H E g z enc₀ (do
          setFace n (f' (← Typed.own z' mat Γ H E (hash (X m)))); pure { sigs := fun _ => none }) d₃ (t', b₀)) :=
    fun m r₃ d₃ e B₃ φ f' t' k => by
      rw [law1_step (o := false) (.map _ (calm_hash _)), law2_bind, law2_hash F B₃ e, PMF.pure_bind, law2_bind, law2_setFace, PMF.pure_bind]
      exact alike_pure k
  have hj := T.duty.job
  have hkey := T.duty.key
  dsimp only at hj hkey
  cases hjob : duty.job
  case keygen =>
    rw [hjob] at hj
    obtain ⟨R, n₀, rfl⟩ := hj
    dsimp only
    rw [LawfulMonad.pure_bind, law2_bind, show law2 Γ H E g z enc₀ (Typed.own z' mat Γ H E (pure (none : Option Digest))) d =
      fun w => .pure ((none, d), w) from rfl, PMF.pure_bind]
    dsimp only
    refine last none r d hr.core hr.books _ _ _ fun nb₄ => ⟨rfl, ?_⟩
    exact fin none r d (.refl _) hr rfl rfl nofun nb₄
  all_goals
    rw [hjob] at hj
    obtain ⟨l, hl⟩ : ∃ l, job'.name = some l := by
      first | (obtain ⟨l, _, -, rfl⟩ := hj; exact ⟨l, rfl⟩) | (obtain ⟨l, _, _, -, rfl⟩ := hj; exact ⟨l, rfl⟩)
    dsimp only
    rw [LawfulMonad.bind_assoc, law1_step (o := false) (.map _ (calm_hash _)), law2_bind, law2_own F (.map _ (calm_hash _)) hr.books hr.core, PMF.pure_bind]
    simp only [ev_map, ev_hash]
    by_cases nb₃ : (r.next z.public mat Γ H E g (.hash (.matrix (mat duty.key.1 duty.key.2.1)))).2.bad
    · exact bad_alike F nb₃ _ _
    have h₃ := hr.hash F _ nb₃
    refine last _ _ _ rfl h₃.books _ _ _ fun nb₄ => ⟨rfl, ?_⟩
    refine fin _ _ _ (next_later F.keeps _ _) h₃ rfl (by rw [hl]; rfl) (fun l hl => ?_) nb₄
    rw [← (hkey l hl).1]
    exact ⟨_, rfl, get_matrix h₃.good (hash_logged F hr.good _ nb₃)⟩
end Gyre.Records.Typed
