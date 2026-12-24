import Gyre.Party.Many.Proof.DeliverStartBatch
import Gyre.Party.Many.Proof.DeliverStartTyped
import Gyre.Records.Proof.TypedDealTools
/-! # The first message -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public Sigs)
open Gyre.Records.Typed (In Node Code Record Sent drive Use numbers roll hellos pairs)
open Gyre.Party.Bridge (Width wd su Seed32 bitsOf bytesOf keyOf digestOf digestBytes mat Sizes)
open Gyre.Party.Drawn (Wallet)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {v : Locks p K} {c : Committee} {a : ℕ}
  {wl : Wallet p}
open Gyre.Records.Typed (Hellos Head Parcel member member_of)
export Gyre.Party.Bridge (wrap_some)
theorem lawT_move (mv) (f : Sent p (primitives p κ K) → Tr p κ K α) : lawT gt gp z H E sign (moveT κ K mv >>= f) w =
    (lawC gt z w.R (drive enc (mat E) su H E z.public mv w.s) w.b).bind fun r => lawT gt gp z H E sign (f r.1.1) ⟨w.d, r.1.2, r.2, w.R⟩ :=
  lawWith_seq _ _ _ _
theorem lawT_draw {γ : Type} [Fintype γ] [Nonempty γ] (f : γ → Tr p κ K α) : lawT gt gp z H E sign (drawT κ K >>= f) w =
    (unif γ).bind fun a => lawT gt gp z H E sign (f a) w := rfl
theorem reads_ora : Reads gt (ora κ gt gp v c a wl sign) :=
  ⟨fun _ _ _ => seen_digest, seen_challenge, fun k sid _ _ => seen_kappa k sid, fun f k sid _ _ y _ hi hl => seen_mask k sid hi hl f y,
    fun k sid _ _ => seen_points k sid⟩
theorem Base.rows {pub x t} (h : Base gt gp pub c a x t) (code : Coded wd p) (M : Hellos p (primitives p κ K)) :
    x.task.rows #{i | (M i).isSome} = t.duty.rows M ∧ t.duty.rows M ≤ p.rows ∧ t.duty.rows M ≤ 2 ^ 30 :=
  duty_rows code h.task.2.2.1 h.task.2.1 (h.task.1 ▸ h.who.T) (h.task.1 ▸ h.who.f) h.sharing (fun k => (h.sign k).2.1) (fun k => by
    obtain ⟨c', e⟩ := Option.isSome_iff_exists.1 (h.target.2 k)
    obtain ⟨-, q₁, q₂, q₃, -⟩ := (h.next c' e).valid
    exact ⟨c', e, (h.next c' e).f, by omega⟩) M

theorem deals : Deals := by
  intro p κ K gt gp z H E Ends sign v c a l₀ n x wl w y t id b seed code S h hid hx hb left
  have hp := h.phased; have hy := h.shaded.phase; have hn := h.noted.past
  unfold Phased at hp
  simp only [hx] at hp hy hn
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉⟩ := h.shaded.who
  obtain ⟨me, hj, seated, -⟩ := h.base.me
  have who := h.base.task.1
  have R : Seated gt gp z.public x.task.who t.duty.who := who ▸ h.base.who
  have ok := h.base.ok
  have named₀ := h.base.name.1
  rw [← named₀] at y₅
  have read := Gives.batchT (gt := gt) (gp := gp) (z := z) (H := H) (E := E) (sign := sign) (w := w) x.task b
  have start : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, batchOf (ora κ gt gp v c a
      { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } sign) x.task b = batchOf (seen κ gt gp) x.task b := fun _ => batchOf_congr rfl rfl rfl
  unfold handleT
  simp only [hy, Shade.at, y₂, y₄, y₅, y₆, y₇, y₁, y₃, List.take_take, min_self]
  rcases hB : batchOf (seen κ gt gp) x.task b with _ | B <;> rw [hB] at read start
  · refine .inl ⟨.malformed, fun k => ?_, read.bind (.pure _)⟩
    simp only [left, Member.start, start]; rfl
  by_cases mine : x.me ∉ B.listed ∨ cut b (1 + B.listed.length + B.listed.idxOf x.me * (helloHead + sigBytes)) helloHead ≠ x.hello.take helloHead
  · refine .inl ⟨.malformed, fun k => ?_, read.bind ?_⟩
    · simp only [left, Member.start, start, if_pos mine]; rfl
    · simp only [if_pos mine]; exact .pure _
  right
  obtain ⟨listedMe, helloMe⟩ := not_or.1 mine
  rw [not_not, me] at listedMe
  rw [not_not, me] at helloMe
  obtain ⟨list, -, c₁, c₂, signedHellos, -, spare, bf, blen⟩ := batchOf_some hB
  have rise := listed_numbers (κ := κ) (K := K) hB R.numbered
  have inside := hellos_member (κ := κ) (K := K) hB R.numbered
  have card : #{i | (hellosOf κ K t.com B b i).isSome} = B.listed.length := by
    conv_rhs => rw [rise, Records.Typed.numbers_length]
  have many : t.com.T ≤ #{i | (hellosOf κ K t.com B b i).isSome} ∧ #{i | (hellosOf κ K t.com B b i).isSome} ≤ t.com.T + t.com.f := by
    rw [card, R.T, R.f]; exact ⟨c₁, c₂⟩
  have more : t.com.f + 2 ≤ #{i | (Records.Typed.listed (hellosOf κ K t.com B b) i).isSome} := by
    have := ok.2.1; have := R.valid.1; have : t.com.f = _ := R.f; have := many.1
    simp only [Records.Typed.listed, Option.isSome_map]; omega
  obtain ⟨r₁, r₂, r₃⟩ := h.base.rows code (hellosOf κ K t.com B b)
  have own : hellosOf κ K t.com B b t.party = some (t.nonce, t.spare.1) := by
    obtain ⟨d, e, q₁, q₂, -⟩ := hello_at (κ := κ) (K := K) hB listedMe
    rw [take_of_cut _ _ (by omega), helloMe, h.base.hello.1] at q₂
    obtain ⟨rfl, e'⟩ := digest_append.1 q₂
    rw [q₁]; exact congrArg (fun e => some (_, e)) e'.symm
  have spares : ∀ l : Party p, ∀ m ∈ hellosOf κ K t.com B b l, B.spare.getD (B.listed.idxOf (num t.com l)) [] = m.2 ∧ κ.validKey m.2 ∧
      (show Bytes from m.2).length = kemBytes := fun l m hm => by
    have hl := hellos_isSome.1 (Option.isSome_of_mem hm)
    have hk := List.idxOf_lt_length_iff.2 hl
    obtain ⟨d, e, q₁, -, q₃, q₄⟩ := hello_at (κ := κ) (K := K) hB hl
    cases q₁.symm.trans hm
    refine ⟨?_, q₃ ▸ (signedHellos _ hk).1, q₄⟩
    rw [spare, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]; exact q₃.symm
  have at' : ∀ l ∈ t.com.members, party κ (publics κ v.ids) c (num t.com l) = some l := fun l hl => by
    rw [h.ground.root.publics, ← h.base.who.member, member_of ok hl]
  have typed := law_deal (h := fixedN gt (detSvc z w.R)) (s := w.b) (fun u q => lawC_calm (o := false) (Records.Typed.calm_ask q) _)
    (fun m => lawC_sign hj m _) hp.1 own inside (lawC_calm (o := false) (Records.Typed.calm_vetted ..) _) (vetted_true R hB named₀) many
    fun l _ => (Still.linkTo _ _ _ _ _ _ _).trans (congrArg (fun u => PMF.pure (u, w.b)) (h.ground.link h.base h.slot (t.duty.who.keys l) _))
  have sid := sid_eq R hB named₀ hb
  generalize ha : (fun k : (Party p → Key) × (Party p → Key) => (⟨t.com, t.party, hellosOf κ K t.com B b,
    fun l => (objectionSigs κ K t.com B b l t.party).isSome,
    gt (.hash (.list t.duty.task (hellos t.com (hellosOf κ K t.com B b)) (pairs t.com (objectionSet κ K t.com B b)))),
    t.duty.rows (hellosOf κ K t.com B b), fun l => (primitives p κ K).wrap (t.duty.who.keys l)
      (bitsOf (nth v.coins a fun k => ((seen κ gt gp).digest 9 (t.duty.who.keys l)).getD k.val 0)), k.1, k.2⟩ : Deck p κ K)) = dk
  let bitsAt (k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32) := dk (fun l => bitsOf (k.1 l), fun l => bitsOf (k.2.1 l))
  have fits : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, Matches gt (ora κ gt gp v c a
      { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } sign) B c (zeros 32) x.link (bitsAt k) := fun k => by
    subst ha
    refine ⟨reads_ora, ok, fun l hl => ⟨inside l hl, (R.small l).trans_lt (by decide)⟩, sid,
      ⟨(roll_listed hB R.numbered).symm, by simp [bitsAt, own], more, (parties_some list).2.2.1⟩, ⟨bf.trans R.f.symm, by rw [blen, ← card, r₁], r₂, r₃⟩,
      fun l hl => ?_, fun l => (mem_objectionSet (κ := κ) (K := K) (b := b)).symm.trans (by simp [objectionSet, bitsAt]), fun l hl _ => ?_⟩
    · show List.ofFn ((party κ (publics κ v.ids) c (num t.com l)).elim 0 k.1) = _
      rw [at' l (inside l hl), bytesOf_bitsOf]; rfl
    · have ml := inside l hl
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hl
      dsimp only [bitsAt, Deck.link] at hm ⊢
      rw [hm]
      by_cases ob : (objectionSigs κ K t.com B b l t.party).isSome = true
      swap
      · obtain ⟨ct, s, e, q₁, q₂, q⟩ := wrap_some S (h.base.who.sizes (h.base.who.mem.1 ml)).2.2
          (nth v.coins a fun k => ((seen κ gt gp).digest 9 (c.linkKey (num t.com l))).getD k.val 0)
        refine ⟨ct, s, (if_neg ob).trans e, q₁, q₂, .trans ?_ q⟩
        simp only [Bool.not_eq_true] at ob; simp only [ob, h.base.who.keys ml]; rfl
      · obtain ⟨ct, s, e, q₁, q₂, q⟩ := wrap_some S (spares l m hm).2.1 (k.2.1 l)
        refine ⟨ct, s, (if_pos ob).trans (.trans ?_ e), q₁, q₂, .trans ?_ q⟩
        swap
        · simp only [ob]; rfl
        show κ.encapsulate _ (List.ofFn ((party κ (publics κ v.ids) c (num t.com l)).elim 0 k.2.1)) = _
        rw [at' l ml, (spares l m hm).1]; rfl
  let sg (k) := enc (.header, gt (.hash (.head (dk k).sid (num t.com t.party) (((dk k).head gt).lines t.com))))
  let text (k) := B.sid ++ byte x.me :: ((dk k).head gt).lines t.com
  let t' (k : (Party p → Key) × (Party p → Key)) : TProc p κ K := { t with
    batch := some ⟨(dk k).sid, hellosOf κ K t.com B b, objectionSet κ K t.com B b⟩, out := k.1, coins := k.2
    own := some ((dk k).head gt, (dk k).parcel gt), mine := fun u => t.com.at ((dk k).poly gt u) t.party }
  let y' (k) (σ : Seed32) : Shade p := { y with
    n := n, me := x.me, party := t.party, com := t.com, task := x.task, name := x.task.name (seen κ gt gp), hello := x.hello.take helloHead
    batch := B, phase := .dealt (((dk k).head gt).lines t.com), seed := List.ofFn σ }
  let w' (k) (σ : Seed32) : World p κ K := ⟨{ w.d with
      shades := w.d.shades.set n (y' k σ), signed := (byte 14 :: text k, (seen κ gt gp).digest 14 (text k)) :: w.d.signed
      twin := w.d.twin || decide (∃ e ∈ w.d.signed, e.1 ≠ byte 14 :: text k ∧ e.2 = (seen κ gt gp).digest 14 (text k)) },
    { w.s with procs := w.s.procs.set n (t' k) }, { w.b with signed := (t.party, sg k) :: w.b.signed }, w.R⟩
  let reply (k) : Bytes := 1 :: ((dk k).head gt).lines t.com ++ signWith z w.R w.b t.party (sg k) ++
    B.listed.flatMap fun l => (((member t.com l).bind ((dk k).parcel gt)).map (parcelBytes κ K)).getD []
  have short : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, (((bitsAt k).head gt).lines t.com).length < 2 ^ 20 := fun k => by
    have := (parties_some list).2.2.1; have : t.com.f = _ := R.f; have := R.formed.2.2.2.1
    rw [Records.Typed.head_length, show ((bitsAt k).head gt).digests.length = _ from (fits k).length_digests, packedLen]; omega
  have named : ∀ k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32, (seen κ gt gp).digest 14 (B.sid ++ byte x.me :: ((bitsAt k).head gt).lines t.com) =
      digestBytes (gt (.hash (.head (bitsAt k).sid (num t.com t.party) (((bitsAt k).head gt).lines t.com)))) := fun k => by
    have := short k
    rw [(fits k).sid, me]
    exact seen_digest rfl ((R.small _).trans_lt (by decide)) (by rw [List.length_append, List.length_cons, length_digestBytes]; omega)
  let key (k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32) : (Party p → Key) × (Party p → Key) :=
    (fun l => bitsOf (k.1 l), fun l => bitsOf (k.2.1 l))
  let O (k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32) := ora κ gt gp v c a { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } sign
  let d (k) := B.deal (O k) x.me (zeros 32) (B.seals (O k) x.task.who x.me (zeros 32) x.link)
  have hd : ∀ k, (d k).header = ((bitsAt k).head gt).lines t.com ∧ (d k).parcels.flatten =
      (B.listed.flatMap fun l => (((member t.com l).bind ((bitsAt k).parcel gt)).map (parcelBytes κ K)).getD []) ∧
      (d k).own = extract (bitsAt k).r fun u => t.com.at ((bitsAt k).poly gt u) t.party := fun k => by
    have j : x.me = (bitsAt k).num (bitsAt k).j := by subst ha; exact me
    have j' : t.party = (bitsAt k).j := by subst ha; rfl
    have j'' : t.com = (bitsAt k).com := by subst ha; rfl
    simp only [d, who, j, j', j'']
    refine ⟨(fits k).header, ?_, (fits k).points _⟩
    rw [(fits k).parcels, (fits k).listed.1, List.flatMap_map, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun l hl => by
      rw [member_of (fits k).ok ((fits k).mem l (Records.Typed.roll_mem.1 hl)), Option.bind_some])
  refine ⟨fun k => reply (key k), fun k => (1 :: (d k).header ++ id.sign (O k) "gyre/header" (B.named (O k) 14 x.me (d k).header) ++ (d k).parcels.flatten,
    { x with batch := B, seed := zeros 32, phase := .dealt (d k).header (d k).own [] }, w' (key k) k.2.2), ?_, fun k => ⟨?_, fun fit => ?_, rfl, ?_, ?_⟩⟩
  · refine .trans ?_ (draws fun k σ => ((((.ok (reply k) : Except Abort Bytes), (w' k σ).d), (w' k σ).s), (w' k σ).b))
    rw [lawT_bind, read.1, PMF.pure_bind]
    simp only [if_neg mine]
    have move : lawC gt z w.R (drive enc (mat E) su H E z.public (.deal n (hellosOf κ K t.com B b) (helloSigs κ K t.com B b)
        (objectionSigs κ K t.com B b)) w.s) w.b =
        (unif _).map fun k => (({ head := some ((dk k).head gt, (dk k).parcel gt), sigs := fun _ => some (signWith z w.R w.b t.party (sg k)) },
          (w' k 0).s), (w' k 0).b) := by
      subst ha
      simp only [drive, Records.Typed.Move.proc, h.proc]
      rw [lawC, lawWith_map, typed, PMF.map_comp]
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
  · exact ⟨⟨rfl, rfl, rfl, fun q => by simp [w', q], _, rfl⟩, ⟨rfl, rfl, _, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ q => q⟩,
      .inl rfl, .inl ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, fun _ q => by cases q⟩⟩
  have trimmed := (bitsAt k).trimmed gt
  refine ⟨y' (key k) k.2.2, t' (key k), h.ground, h.slot,
    List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.shade).1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h.proc).1,
    { h.base with }, ?_, ⟨⟨rfl, rfl, rfl, rfl, named₀, rfl, rfl, y₈, y₉⟩, h.shaded.same, ⟨congrArg _ (hd k).1.symm, rfl, rfl⟩⟩, fun e he => ?_,
    fun q => nodup_noted h.noted.apart (fun e he => (hn e he).2.elim) q, ?_⟩
  · subst ha
    refine ⟨⟨_, hellosOf κ K t.com B b, objectionSet κ K t.com B b⟩, ⟨rfl, sid, ⟨rise, fun l hl => inside l (mem_filter.1 hl).2,
      by simp [members, t', own], many⟩, spares, fun _ _ => mem_objectionSet.symm,
      ⟨(fits k).size.1, (fits k).size.2.1, r₁, r₂⟩, ⟨rfl, rfl, rfl⟩, _, _, rfl, fun l => ⟨?_, fun e he => ?_⟩⟩,
      ⟨⟨_, _, rfl, (hd k).1, (fits k).length_digests.trans card.symm, fun e he => if_neg (not_le.2 he), ?_⟩, ?_, ?_, hp.2.1, hp.2.2.1,
        hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩, rfl, hp.2.2.2.1⟩
    · simp only [Deck.parcel, members, mem_filter, mem_univ, true_and]; split_ifs with q <;> simp [q, t']
    · obtain ⟨q, e'⟩ := Option.ite_none_right_eq_some.1 he; cases e'; exact if_pos q.1
    · erw [Records.Typed.coefficients_values ok (fits k).mem (Nat.le_of_succ_le more) (Records.Typed.cut_header _ (fun _ => Records.cut_through ..) _),
        Reshare.header_passes', trimmed]
      rfl
    · show (d k).own.length = B.len
      rw [(hd k).2.2, length_extract]; exact (fits k).size.2.1.symm
    · show Keyed.Typed.embed _ (d k).own = _
      rw [(hd k).2.2, typed_embed]
      refine (embed_extract _ _).trans (funext fun u => ?_)
      have := congrFun trimmed u
      unfold trim at this ⊢
      split_ifs at this ⊢
      · show 0 = Reshare.Committee.at _ _ _
        rw [← this, Reshare.Committee.at_zero]
      · rfl
  · rcases List.mem_cons.1 he with rfl | he
    exacts [⟨rfl, rfl⟩, (hn e he).2.elim]
  · obtain ⟨l, k₁, k₂⟩ := h.noted.log
    refine ⟨(t.party, sg (key k)) :: l, congrArg _ k₁, ?_⟩
    rw [List.map_cons, drop_enc, ← named k]
    exact k₂.cons _
end Gyre.Party.Many
