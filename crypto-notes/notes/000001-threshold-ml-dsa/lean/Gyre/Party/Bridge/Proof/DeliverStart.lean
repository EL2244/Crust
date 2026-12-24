import Gyre.Party.Bridge.Proof.DeliverStartBytes
import Common.Ladder.Proof.Convolve
/-! # The first message -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Use)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ}
  {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {wl : Drawn.Wallet p}
open Gyre.Keyed.Typed (Hellos Head Parcel)
/-- Keys and coins as bytes and as bits. -/
def bits : Seed32 ≃ Key := .ofBijective bitsOf ⟨fun a b e => List.ofFn_injective (by rw [← bytesOf_bitsOf, e, bytesOf_bitsOf]),
  fun k => ⟨_, keyOf_bytesOf k⟩⟩
def drawn (n : ℕ) : ((Fin n → Seed32) × (Fin n → Seed32) × Seed32) ≃ (((Fin n → Key) × (Fin n → Key)) × Seed32) :=
  (Equiv.prodAssoc ..).symm.trans (.prodCongr (.prodCongr (.piCongrRight fun _ => bits) (.piCongrRight fun _ => bits)) (.refl _))
theorem draws {n : ℕ} (F : (Fin n → Key) × (Fin n → Key) → Seed32 → α) :
    ((unif _).bind fun k => (unif _).bind fun σ => PMF.pure (F k σ)) =
      (unif ((Fin n → Seed32) × (Fin n → Seed32) × Seed32)).map fun k => F (fun l => bitsOf (k.1 l), fun l => bitsOf (k.2.1 l)) k.2.2 := by
  have := congrArg (PMF.map fun y => F y.1 y.2) ((unif_map_equiv (drawn n)).trans Ladder.unif_prod)
  rw [PMF.map_comp, PMF.map_bind] at this
  refine .trans ?_ this.symm
  simp only [PMF.map_comp]
  rfl
theorem task_rows (code : CodedFor wd p) {x : Member} {t : TProc p κ} (hb : Base gt gp c x t) (hT : c.T = p.T) (hf : c.f = p.f)
    (M : Hellos p (prims κ)) (many : p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f) :
    x.task.rows #{i | (M i).isSome} = Gyre.Keyed.Typed.rows t.job M ∧ Gyre.Keyed.Typed.rows t.job M ≤ p.rows ∧
      Gyre.Keyed.Typed.rows t.job M ≤ 2 ^ 30 := by
  obtain ⟨who, -, -, wide, -, means⟩ := hb.task
  have suite : x.task.suite = su := by rw [Task.suite, wide]; rfl
  have used : p.used = rowsUsed x.task.suite p.T p.f := by
    funext o m; rw [suite]; cases o; exacts [code.1 m, code.2.1 _ m]
  have same : #(listed (Gyre.Keyed.Typed.listed M)) = #{i | (M i).isSome} := by congr 1; ext; simp [listed, Gyre.Keyed.Typed.listed]
  have both : x.task.rows #{i | (M i).isSome} ≤ p.rows ∧ x.task.values ≤ 2 ^ 30 := by
    rcases hj : t.job with _ | ⟨name, ww, BB⟩ <;> rw [hj] at means
    · have := (code.2.2 0 (by omega) _ many.1 many.2).1
      rw [code.1] at this
      simpa only [Task.rows, Task.values, show x.task.kind = _ from means, who, hT, hf, reduceCtorEq, if_false, and_iff_left (by norm_num :
        2944 + 11544 ≤ 2 ^ 30)] using this
    · obtain ⟨k, -, -, rfl⟩ := means
      have few := (hb.sign k).2.1
      have := (code.2.2 _ few _ many.1 many.2).2
      rw [code.2.1] at this
      refine ⟨by simpa only [Task.rows, Task.values, k, who, hf, suite, if_true] using this, ?_⟩
      have : x.task.attempts * su.len ≤ 64 * 2 ^ 20 := Nat.mul_le_mul few (by unfold su suiteOf; split <;> decide)
      simp only [Task.values, k, suite]; omega
  have e := rows_eq means (who ▸ hT) (who ▸ hf) used (Gyre.Keyed.Typed.listed M) (by rw [same]; exact both.1)
  have e' : Gyre.Keyed.Typed.rows t.job M = x.task.rows #{i | (M i).isSome} := by
    rw [← same, ← e, Gyre.Keyed.Typed.rows]; cases t.job <;> rfl
  exact ⟨e'.symm, e' ▸ both.1, e' ▸ (rows_le_values _ _).trans both.2⟩
theorem wrap_some (S : Sizes κ) {ek : Bytes} (h : κ.validKey ek) (k : Seed32) : ∃ ct s : Bytes, κ.encapsulate ek (List.ofFn k) = some (ct, s) ∧
    ct.length = kemBytes ∧ s.length = 32 ∧ (prims κ).wrap ek (bitsOf k) = (ct, keyOf s) := by
  obtain ⟨⟨ct, s⟩, e, l₁, l₂⟩ := S.wraps ek (List.ofFn k) List.length_ofFn h
  have e' : κ.encapsulate ek (bytesOf (bitsOf k)) = some (ct, s) := by rw [bytesOf_bitsOf]; exact e
  exact ⟨ct, s, e, l₁, l₂, congrArg (fun o : Option (Bytes × Bytes) => ((o.getD (zeros kemBytes, zeros 32)).1,
    keyOf (o.getD (zeros kemBytes, zeros 32)).2)) e'⟩
theorem batchOf_congr {O O' : Oracles} {x b} (h₁ : O.digest = O'.digest) (h₂ : O.verify = O'.verify) (h₃ : O.validKey = O'.validKey) :
    batchOf O x b = batchOf O' x b := by
  have a : Committee.signed O = Committee.signed O' := by funext c i u y s; rw [Committee.signed, Committee.signed, h₂]
  have b : objectionText O = objectionText O' := by funext c i l; rw [objectionText, objectionText, h₁]
  have c : helloText O = helloText O' := by funext c i l; rw [helloText, helloText, h₁]
  have d : Task.name O = Task.name O' := by funext x; simp only [Task.name, Committee.name, Committee.purpose, keyName, h₁]
  have e : objections O = objections O' := by funext c i l k; unfold objections; rw [a, b]
  unfold batchOf
  rw [a, c, d, e, h₁, h₃]
theorem lawT_move (mv) (f : Sent p (prims κ) → Tr p κ α) : lawT gt gp z H E sign (moveT κ mv >>= f) w =
    (lawC gt z w.R (drive enc (mat E) su H E z.public mv w.s) w.b).bind fun r => lawT gt gp z H E sign (f r.1.1) ⟨w.d, r.1.2, r.2, w.R⟩ :=
  lawWith_seq _ _ _ _
theorem lawT_draw {γ : Type} [Fintype γ] [Nonempty γ] (f : γ → Tr p κ α) : lawT gt gp z H E sign (drawT κ >>= f) w =
    (unif γ).bind fun a => lawT gt gp z H E sign (f a) w := rfl

theorem deals : Deals := by
  intro p κ gt gp z H E Ends sign v c c₀ l₀ n x wl w y t id b seed ok code S h hid hx hb left
  have N : p.N < 256 := by have := ok.1; omega
  have hp := h.phased; have hy := h.shaded.phase; have hn := h.noted.past
  unfold Phased at hp
  simp only [hx] at hp hy hn
  obtain ⟨y₁, y₂, y₃, y₄, -, y₆⟩ := h.shaded.who
  obtain ⟨me, hj⟩ := h.base.me
  obtain ⟨who, -, target, -⟩ := h.base.task
  have G := h.ground
  have read := Gives.batchT (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := w) target b
  have start : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, batchOf (Drawn.oracles κ (glued κ wd gt gp) c v x.me { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } sign) x.task b =
      batchOf (seen κ gt gp) x.task b := fun _ => batchOf_congr rfl rfl rfl
  unfold handleT
  simp only [hy, y₂, y₄, y₆, y₁, y₃, List.take_take, min_self]
  rcases hB : batchOf (seen κ gt gp) x.task b with _ | B <;> rw [hB] at read start
  · refine .inl ⟨.malformed, fun k => ?_, Gives.get.bind ?_⟩
    · simp only [left, Member.start, start]; rfl
    · rw [h.record.1]; exact read.bind (.pure _)
  by_cases mine : x.me ∉ B.listed ∨ cut b (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes)) helloHead ≠ x.hello.take helloHead
  · refine .inl ⟨.malformed, fun k => ?_, Gives.get.bind ?_⟩
    · simp only [left, Member.start, start, if_pos mine]; rfl
    · rw [h.record.1]; refine read.bind ?_; simp only [if_pos mine]; exact .pure _
  right
  obtain ⟨listedMe, helloMe⟩ := not_or.1 mine
  rw [not_not, me] at listedMe
  rw [not_not, me] at helloMe
  obtain ⟨-, -, c₁, c₂, hellos, -, spare, bf, blen⟩ := batchOf_some hB
  have rise := listed_rising (p := p) G.sizes.1 who hB
  have card : #{i | (hellosOf (p := p) κ B b i).isSome} = B.listed.length := by rw [rise, length_rising]
  have many : p.T ≤ #{i | (hellosOf (p := p) κ B b i).isSome} ∧ #{i | (hellosOf (p := p) κ B b i).isSome} ≤ p.T + p.f := by
    rw [card, ← G.sizes.2.1, ← G.sizes.2.2.1, ← who]; exact ⟨c₁, c₂⟩
  obtain ⟨r₁, r₂, r₃⟩ := task_rows code h.base G.sizes.2.1 G.sizes.2.2.1 _ many
  have own : hellosOf κ B b t.party = some (t.nonce, t.spare.1) := by
    obtain ⟨d, e, q₁, q₂, -⟩ := hello_at hB listedMe
    rw [take_of_cut _ _ (by omega), helloMe, h.base.hello.1] at q₂
    obtain ⟨rfl, e'⟩ := digest_append.1 q₂
    rw [q₁]; exact congrArg (fun e => some (_, e)) e'.symm
  have spares : ∀ l : Party p, ∀ m ∈ hellosOf κ B b l, B.spare.getD (B.listed.idxOf (num l)) [] = m.2 ∧ κ.validKey m.2 ∧
      (show Bytes from m.2).length = kemBytes := fun l m hm => by
    have hl := hellos_isSome.1 (Option.isSome_of_mem hm)
    have hk := List.idxOf_lt_length_iff.2 hl
    obtain ⟨d, e, q₁, -, q₃, q₄⟩ := hello_at hB hl
    cases q₁.symm.trans hm
    refine ⟨?_, q₃ ▸ (hellos _ hk).1, q₄⟩
    rw [spare, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]; exact q₃.symm
  have typed := lawC_deal (gt := gt) (R := w.R) hj hp.1 own (vetted_true G.sizes.1 who hB ok h.base.name G) many (G.link _ hj)
  have sid := sid_eq G.sizes.1 who hB ok h.base.name hb
  generalize ha : (fun k : (Party p → Key) × (Party p → Key) => (⟨t.party, hellosOf κ B b, fun l => (objectionSigs κ B b l t.party).isSome,
    gt (.hash (.list t.task (hellosOf κ B b) (objectionSet κ B b))), Gyre.Keyed.Typed.rows t.job (hellosOf κ B b),
    fun l => (prims κ).wrap (c.linkKey (num l)) (bitsOf (v.coins t.party l)), k.1, k.2⟩ : Deck p κ)) = a
  let bitsAt (k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32) := a (fun l => bitsOf (k.1 l), fun l => bitsOf (k.2.1 l))
  have fits : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, Matches gt gp (Drawn.oracles κ (glued κ wd gt gp) c v x.me
      { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } sign) B c (zeros 32) x.link (bitsAt k) := fun k => by
    subst ha
    have same : listed (Gyre.Keyed.Typed.listed (hellosOf (p := p) κ B b)) = ({i | (hellosOf (p := p) κ B b i).isSome} : Finset (Party p)) := by
      ext; simp [listed, Gyre.Keyed.Typed.listed]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, sid, ⟨by show _ = Party.rising (listed (Gyre.Keyed.Typed.listed (hellosOf κ B b))); rw [same]; exact rise, by simp [bitsAt, own], ?_⟩, ⟨bf.trans (who ▸ G.sizes.2.2.1), by rw [blen, ← card, r₁], r₂, r₃⟩,
      fun l => ?_, fun l => (mem_objectionSet (κ := κ) (b := b)).symm.trans (by simp [objectionSet, bitsAt]), fun l hl => ?_⟩
    · have := ok.2.1; have := G.sizes.2.2.2; have := many.1
      show p.f + 2 ≤ #(listed (Gyre.Keyed.Typed.listed (hellosOf κ B b)))
      rw [same]; omega
    · show List.ofFn ((Drawn.party p (num l)).elim 0 k.1) = _
      rw [party_num, bytesOf_bitsOf]; rfl
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hl
      dsimp only [bitsAt, Deck.link] at hm ⊢
      rw [hm]
      by_cases ob : (objectionSigs κ B b l t.party).isSome = true
      swap
      · obtain ⟨ct, s, e, q₁, q₂, q⟩ := wrap_some S (G.keys l).2.2.2.2 (v.coins t.party l)
        refine ⟨ct, s, (if_neg ob).trans (.trans ?_ e), q₁, q₂, .trans ?_ q⟩
        swap
        · simp only [Bool.not_eq_true] at ob; simp only [ob]
        show κ.encapsulate _ (List.ofFn ((Drawn.party p x.me).elim 0 fun i => ((List.finRange p.N).find? fun l' =>
          (seen κ gt gp).digest 9 (c.linkKey (num l)) = (seen κ gt gp).digest 9 (c.linkKey (l'.val + 1))).elim 0 (v.coins i))) = _
        rw [me, party_num, Option.elim_some]
        rcases e' : (List.finRange p.N).find? _ with _ | l'
        · exact absurd (List.find?_eq_none.1 e' l (List.mem_finRange l)) (by simp [num])
        · obtain rfl := G.apart l l' (of_decide_eq_true (List.find?_some e' :)); rfl
      · obtain ⟨ct, s, e, q₁, q₂, q⟩ := wrap_some S (spares l m hm).2.1 (k.2.1 l)
        refine ⟨ct, s, (if_pos ob).trans (.trans ?_ e), q₁, q₂, .trans ?_ q⟩
        swap
        · simp only [ob]
        show κ.encapsulate _ (List.ofFn ((Drawn.party p (num l)).elim 0 k.2.1)) = _
        rw [party_num, (spares l m hm).1]; rfl
  let sg (k) := enc (.header, gt (.hash (.head (a k).sid t.party ((a k).head gt))))
  let text (k) := B.sid ++ byte x.me :: Head.bytes ((a k).head gt)
  let t' (k : (Party p → Key) × (Party p → Key)) : TProc p κ := { t with
    batch := some ⟨(a k).sid, hellosOf κ B b, objectionSet κ B b⟩, out := k.1, coins := k.2, own := some ((a k).head gt, (a k).parcel gt)
    mine := fun u => ((a k).poly gt u).at t.party }
  let y' (k) (σ : Seed32) : Shade p := { y with
    n := n, me := x.me, party := t.party, task := x.task, hello := x.hello.take helloHead, batch := B
    phase := .dealt (Head.bytes ((a k).head gt)), seed := List.ofFn σ }
  let w' (k) (σ : Seed32) : World p κ := ⟨{ w.d with
      shades := w.d.shades.set n (y' k σ), signed := (byte 14 :: text k, (seen κ gt gp).digest 14 (text k)) :: w.d.signed
      twin := w.d.twin || decide (∃ e ∈ w.d.signed, e.1 ≠ byte 14 :: text k ∧ e.2 = (seen κ gt gp).digest 14 (text k)) },
    { w.s with procs := w.s.procs.set n (t' k) }, { w.b with signed := (t.party, sg k) :: w.b.signed }, w.R⟩
  let reply (k) : Bytes := 1 :: Head.bytes ((a k).head gt) ++ signWith z w.R w.b t.party (sg k) ++
    B.listed.flatMap fun l => (((Drawn.party p l).bind ((a k).parcel gt)).map (parcelBytes κ)).getD []
  have short : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, (Head.bytes ((bitsAt k).head gt)).length < 2 ^ 20 := fun k => by
    have := ok.1; have := ok.2.1; have := ok.2.2.1; have := many.2
    rw [length_head, show ((bitsAt k).head gt).digests.length = _ from (fits k).length_digests ok, ← card, packedLen]; omega
  have named : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, (seen κ gt gp).digest 14 (B.sid ++ byte x.me :: Head.bytes ((bitsAt k).head gt)) =
      digestBytes (gt (.hash (.head (bitsAt k).sid t.party ((bitsAt k).head gt)))) := fun k => by
    have := short k
    rw [(fits k).sid, me]
    exact seen_digest N rfl trivial (by rw [List.length_append, List.length_cons, length_digestBytes]; omega)
  let key (k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32) : (Party p → Key) × (Party p → Key) :=
    (fun l => bitsOf (k.1 l), fun l => bitsOf (k.2.1 l))
  let O (k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32) := Drawn.oracles κ (glued κ wd gt gp) c v x.me
    { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } sign
  let d (k) := B.deal (O k) x.me (zeros 32) (B.seals (O k) x.task.who x.me (zeros 32) x.link)
  have hd : ∀ k, (d k).header = Head.bytes ((bitsAt k).head gt) ∧ (d k).parcels.flatten =
      (B.listed.flatMap fun l => (((Drawn.party p l).bind ((bitsAt k).parcel gt)).map (parcelBytes κ)).getD []) ∧
      (d k).own = extract (bitsAt k).r fun u => ((bitsAt k).poly gt u).at t.party := fun k => by
    have j : x.me = num (bitsAt k).j := by subst ha; exact me
    have j' : t.party = (bitsAt k).j := by subst ha; rfl
    simp only [d, who, j, j']
    refine ⟨(fits k).header ok, ?_, (fits k).points ok _⟩
    rw [(fits k).parcels ok, (fits k).roll ok, List.flatMap_map, List.flatMap_def]
    simp only [party_num, Option.bind_some]
  refine ⟨fun k => reply (key k), fun k => (1 :: (d k).header ++ id.sign (O k) "gyre/header" (B.named (O k) 14 x.me (d k).header) ++ (d k).parcels.flatten,
    { x with batch := B, seed := zeros 32, phase := .dealt (d k).header (d k).own [] }, w' (key k) k.2.2), ?_, fun k => ⟨?_, fun fit => ?_, rfl, ?_, ?_⟩⟩
  · refine .trans ?_ (draws fun k σ => ((((.ok (reply k) : Except Abort Bytes), (w' k σ).d), (w' k σ).s), (w' k σ).b))
    rw [lawT_bind, Gives.get.1, PMF.pure_bind]
    simp only [h.record.1]
    rw [lawT_bind, read.1, PMF.pure_bind]
    simp only [if_neg mine]
    have move : lawC gt z w.R (drive enc (mat E) su H E z.public (.deal n (hellosOf κ B b) (helloSigs κ B b) (objectionSigs κ B b)) w.s) w.b =
        (unif _).map fun k => (({ head := some ((a k).head gt, (a k).parcel gt), sigs := fun _ => some (signWith z w.R w.b t.party (sg k)) },
          (w' k 0).s), (w' k 0).b) := by
      subst ha
      simp only [drive, Gyre.Keyed.Typed.Move.proc, h.record.2, h.proc]
      rw [lawC, lawWith_map, ← lawC, typed, PMF.map_comp, ← h.record.2]
      rfl
    refine (lawT_move _ _).trans ((congrArg (PMF.bind · _) move).trans ?_)
    rw [PMF.bind_map]
    refine congrArg _ (funext fun k => ?_)
    simp only [Function.comp_apply]
    rw [lawT_draw]
    refine congrArg _ (funext fun σ => ?_)
    obtain ⟨k, rfl, rfl⟩ : ∃ k', key k' = k ∧ k'.2.2 = σ := ⟨(drawn p.N).symm (k, σ), Prod.mk.inj ((drawn p.N).apply_symm_apply (k, σ))⟩
    have := short k
    subst ha
    refine And.left (Gives.bind (w'' := w' (key k) k.2.2) (Gives.setShade _) ((Gives.noteSig 14 _ ?_).bind ?_))
    · rw [List.length_append, List.length_cons, sid, length_digestBytes]; exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left this _) _) (by norm_num)
    · exact .pure _
  · simp only [left, Member.start, start, if_neg mine]; rfl
  · simp only [reply, (hd k).1, (hd k).2.1]
    rw [Batch.named, show (O k).digest 14 _ = _ from named k, show "gyre/header" = useText .header from rfl, sign_eq hid fit]
  · exact ⟨⟨rfl, rfl, rfl, rfl, fun q => by simp [w', q], _, rfl⟩, ⟨rfl, rfl, rfl, rfl, _, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩,
      .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ q => by cases q⟩⟩
  have trimmed := (bitsAt k).trimmed (gt := gt)
  refine ⟨y' (key k) k.2.2, t' (key k), { G with }, h.record,
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.shade).1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.proc).1,
    ⟨h.base.me, h.base.task, h.base.sign, h.base.name, h.base.key, h.base.share, h.base.hello, h.base.approved⟩, ?_,
    ⟨⟨rfl, rfl, rfl, rfl, h.shaded.who.2.2.2.2.1, rfl⟩, h.shaded.same, ⟨congrArg _ (hd k).1.symm, rfl, rfl⟩⟩, fun e he => ?_, fun q => nodup_noted h.noted.apart (fun e he => (hn e he).2.elim) q, ?_⟩
  · subst ha
    refine ⟨⟨_, hellosOf κ B b, objectionSet κ B b⟩, ⟨rfl, sid, ⟨rise, by simp [members, t', own], many⟩, spares, fun _ _ => mem_objectionSet.symm,
      ⟨(fits k).size.1, (fits k).size.2.1, r₁, r₂⟩, ⟨rfl, rfl, rfl⟩, _, _, rfl, fun l => ⟨?_, fun e he => ?_⟩⟩,
      ⟨⟨_, _, rfl, (hd k).1, ((fits k).length_digests ok).trans card.symm, ?_⟩, ?_, ?_, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
        hp.2.2.2.2.2.2⟩, rfl, hp.2.2.2.1⟩
    · simp only [Deck.parcel, members, mem_filter, mem_univ, true_and]; split_ifs with q <;> simp [q, t']
    · obtain ⟨-, e'⟩ := Option.ite_none_right_eq_some.1 he; cases e'; rfl
    · erw [Gyre.Keyed.Typed.coefficients_values ok (by
        have := ok.2.1; have := many.1; simp only [Gyre.Keyed.Typed.listed, Option.isSome_map]; omega), header_passes, trimmed]
      rfl
    · show (d k).own.length = B.len
      rw [(hd k).2.2, length_extract]; exact (fits k).size.2.1.symm
    · show Gyre.Keyed.Typed.embed _ (d k).own = _
      rw [(hd k).2.2, typed_embed]
      refine (embed_extract _ _).trans (funext fun u => ?_)
      have := congrFun trimmed u
      unfold trim at this ⊢
      split_ifs at this ⊢
      · show 0 = Engine.Poly.at _ _
        rw [← this]; simp [Engine.Poly.at]
      · rfl
  · rcases List.mem_cons.1 he with rfl | he
    exacts [⟨rfl, rfl⟩, (hn e he).2.elim]
  · obtain ⟨l, k₁, k₂⟩ := h.noted.log
    refine ⟨(t.party, sg (key k)) :: l, congrArg _ k₁, ?_⟩
    rw [List.map_cons, drop_enc, ← named k]
    exact k₂.cons _
end Gyre.Party.Bridge
