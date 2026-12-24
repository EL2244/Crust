import Gyre.Party.Many.Proof.DeliverSteps
import Gyre.Party.Many.Proof.DeliverClaims
/-! # The gifts of a resharing, on bytes and in the typed process -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Keyed.Typed (opens)
open Gyre.Records (Book)
open Gyre.Records.Typed (In Held Sent drive tagsOn valid numbers everyone)
open Gyre.Party.Bridge (Seed32 bitsOf bytesOf keyOf digestOf digestBytes kept Sizes events length_digestBytes bytesOf_bitsOf)
open Gyre.Party.Drawn (Wallet)
set_option linter.unusedSectionVars false
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} {gt : (x : In p (primitives p κ K)) → x.Out} {gp : Table} {z : Ring p (primitives p κ K)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ K} {n : ℕ} {t : TProc p κ K} {B : TBatch p κ K}
  {v : Locks p K} {c c' : Committee} {sl : ℕ} {x : Member} {wl : Wallet p} {r : Run} {id : Identity}
  {L : (primitives p κ K).kem.EK → (primitives p κ K).kem.CT × Key}
open Gyre.Records.Typed (Gift calm_hash calm_ask calm_sharing)
variable (gt t L) in
/-- The parcel of a giver for each newcomer, under the links `L`. -/
def parcelsOf (sid V : Digest) (u : List Fq) : Party p → Option (Gift (primitives p κ K)) := fun l =>
  let e := L (t.duty.next.keys l)
  if l ∈ t.duty.next.com.members then
    some (e.1, fun k => (Reshare.slice u l).getD k 0 + nth (gt (.give e.2 e.1 sid V (num t.com t.party) (num t.duty.next.com l))) k)
  else none
variable (gt t) in
def digestsOf (q : Party p → Option (Gift (primitives p κ K))) : List Digest :=
  (everyone t.duty.next.com).map fun j => (q j).elim 0 fun g => gt (.hash (.gift g))
/-- The release of a resharing. -/
theorem gives_gifts {V : Records.Typed.Seen p} (A : Going w n t B V) {a m u k l y q d} (hj : t.duty.job = .reshare a m) (hC : t.party ∉ p.C)
    (hc : Records.Typed.place su H E t = (.tell u k, l))
    (hl : ∀ ek, evC gt z w.b (Records.Typed.linkTo w.s.seeds t.slot t.party t.duty.purpose t.com ek) = some (L ek))
    (hy : y = gt (.hash (.statement (if l then 3 + opens (t.plan su H E B V) V.rest else 2) B.sid V.V (gt (.hash (.body []))))))
    (hq : q = parcelsOf gt t L B.sid V.V u) (hd : d = gt (.hash (.given t.duty.task B.sid V.V (digestsOf gt t q)))) :
    Gives gt gp z H E sign (moveT κ K (.release n)) w
      { parcels := q, digests := digestsOf gt t q, sigs := fun _ => some (signWith z w.R w.b t.party (enc (.given, d))) }
      { w with
        s := { (w.put n (after gt (say t y) V .told)).s with first := marked w.s l t.duty B.sid V.V 0 }
        b := { w.b with signed := (t.party, enc (.given, d)) :: w.b.signed } } := by
  have e := A.drive (H := H) (E := E) (z := z) (mv := .release n) trivial rfl
  simp only [Records.Typed.step, hc, A.live, A.seen, hj] at e
  have far : evC gt z w.b (Records.Typed.reach w.s.seeds t) =
      some fun j => if j ∈ t.duty.next.com.members then some (L (t.duty.next.keys j)) else none := by
    simp only [Records.Typed.reach, evC_map, evC_each, apply_ite (evC gt z w.b), hl, evC_pure]
    exact if_neg fun ⟨j, hj, q⟩ => by simp [hj] at q
  have still : Still gt z w.R (Records.Typed.reach w.s.seeds t) := .map _ (.each fun j => by
    split_ifs; exacts [.linkTo _ _ _ _ _ _, .pure _])
  refine .move ?_
  rw [e, lawC_step (o := false) (calm_sharing ..), still.step, far]
  dsimp only
  have eq : (evC gt z w.b (each p.N fun l => (if l ∈ t.duty.next.com.members then some (L (t.duty.next.keys l)) else none).elim (pure none) fun e =>
      (fun y : Keyed.Long => some (e.1, fun k : Fin (5 * 256) => (Reshare.slice u l).getD k 0 + nth y k)) <$>
        Records.Typed.ask (.give e.2 e.1 B.sid V.V (t.num t.party) (num t.duty.next.com l))) : Party p → Option (Gift (primitives p κ K))) = q := by
    rw [evC_each, hq]; funext l; unfold parcelsOf; split_ifs <;> rfl
  have ed : evC gt z w.b ((everyone t.duty.next.com).mapM fun j => (q j).elim (pure 0) fun g => Records.Typed.hash (.gift g)) = digestsOf gt t q := by
    rw [evC_mapM]; exact List.map_congr_left fun j _ => by cases q j <;> rfl
  have sg : lawC gt z w.R (Records.Typed.signGifts enc t.party t.duty B.sid V.V q) w.b =
      .pure ({ parcels := q, digests := digestsOf gt t q, sigs := fun _ => some (signWith z w.R w.b t.party (enc (.given, d))) },
        { w.b with signed := (t.party, enc (.given, d)) :: w.b.signed }) := by
    refine (lawC_step (o := false) (.mapM (fun _ => .elim (.pure _) fun _ => calm_hash _) _) _ _).trans ?_
    rw [ed, Records.Typed.signOn, lawC, lawWith_seq, ← lawC, lawC_step (o := false) (calm_hash _), evC_hash, ← hd, lawC_sign hC, PMF.pure_bind]
    rfl
  refine (lawC_step (o := false) (.each fun _ => .elim (.pure _) fun _ => .map _ calm_ask) _ _).trans ?_
  erw [eq]
  rw [lawC_step (o := false) (.map _ (calm_hash _)), lawC, lawWith_seq, ← lawC, sg, PMF.pure_bind]
  simp only [World.put, say, after, A.live, A.seen, evC_map, evC_hash, hy, marked, Breaks, hj]
  split_ifs <;> rfl
/-- A link on bytes is the encapsulation under the coins of the table. -/
theorem ora_link (S : Sizes κ) {ek : Bytes} (ok : κ.validKey ek) (link : Bytes) :
    ∃ ct secret : Bytes, linkTo (ora κ gt gp v c sl wl sign) link ek = some (ct, secret) ∧ ct.length = kemBytes ∧ secret.length = 32 ∧
      (primitives p κ K).wrap ek (bitsOf (nth v.coins sl fun k => ((seen κ gt gp).digest 9 ek).getD k.val 0)) = (ct, keyOf secret) := by
  obtain ⟨⟨ct, secret⟩, e, l₁, l₂⟩ := S.wraps ek (bytesOf (bitsOf (nth v.coins sl fun k => ((seen κ gt gp).digest 9 ek).getD k.val 0)))
    (Bridge.length_bytesOf _) ok
  refine ⟨ct, secret, ?_, l₁, l₂, congrArg
    (fun o : Option (Bytes × Bytes) => ((o.getD (zeros kemBytes, zeros 32)).1, keyOf (o.getD (zeros kemBytes, zeros 32)).2)) e⟩
  rw [bytesOf_bitsOf] at e; exact e
/-- The reply of a giver on bytes. -/
theorem give_eq (b : Base gt gp z.public c sl x t) (h : Dealt gt x wl t B) (ht : x.task.target = some c')
    (hL : ∀ ek : Bytes, κ.validKey ek → ∃ ct secret : Bytes, linkTo (ora κ gt gp v c sl wl sign) x.link ek = some (ct, secret) ∧
      ct.length = kemBytes ∧ secret.length = 32 ∧ L ek = (ct, keyOf secret))
    {V τ q} (view : r.view = digestBytes V) (hq : q = parcelsOf gt t L B.sid V (Reshare.gifts t.duty.next.com t.s1 τ)) :
    (seen κ gt gp).digest 22 (digestBytes t.duty.task ++ x.batch.sid ++ digestBytes V ++ ((digestsOf gt t q).map digestBytes).flatten) =
      digestBytes (gt (.hash (.given t.duty.task B.sid V (digestsOf gt t q)))) ∧
    (digestBytes t.duty.task ++ x.batch.sid ++ digestBytes V ++ ((digestsOf gt t q).map digestBytes).flatten).length + 1 < 2 ^ 64 ∧
    x.give (ora κ gt gp v c sl wl sign) id r ((everyone t.duty.next.com).flatMap (Reshare.slice (Reshare.gifts t.duty.next.com t.s1 τ))) =
      8 :: ((digestsOf gt t q).map digestBytes).flatten ++ id.sign (ora κ gt gp v c sl wl sign) (useText .given)
        (digestBytes (gt (.hash (.given t.duty.task B.sid V (digestsOf gt t q))))) ++
        (everyone t.duty.next.com).flatMap fun j => (q j).elim [] (giftBytes κ K) := by
  have S := b.next c' ht
  have len : (digestBytes t.duty.task ++ x.batch.sid ++ digestBytes V ++ ((digestsOf gt t q).map digestBytes).flatten).length + 1 < 2 ^ 64 := by
    have : (digestsOf gt t q).length ≤ 128 := by
      rw [digestsOf, List.length_map, Records.Typed.everyone_length]; exact S.few Subset.rfl
    rw [h.sid]
    simp only [List.length_append, length_digestBytes, Bridge.length_rows (n := 64) (l := (digestsOf gt t q).map digestBytes) (by simp),
      List.length_map]
    omega
  have e₂ : (seen κ gt gp).digest 22 (digestBytes t.duty.task ++ x.batch.sid ++ digestBytes V ++ ((digestsOf gt t q).map digestBytes).flatten) =
      digestBytes (gt (.hash (.given t.duty.task B.sid V (digestsOf gt t q)))) := by
    rw [h.sid] at len ⊢; exact seen_digest rfl trivial len
  have one (j) (hj : j ∈ everyone t.duty.next.com) : ∃ g, q j = some g ∧ (seen κ gt gp).digest 23 (giftBytes κ K g) = digestBytes (gt (.hash (.gift g))) ∧
      ((linkTo (ora κ gt gp v c sl wl sign) x.link (c'.linkKey (num t.duty.next.com j))).elim [] fun (ct, secret) => ct ++ pack ((List.range 1280).map fun i =>
        (ora κ gt gp v c sl wl sign).givePad secret x.batch.sid x.me (num t.duty.next.com j) r.view ct i +
          (c'.all.flatMap (gift t.duty.next.com.f t.s1 τ)).getD (1280 * (num t.duty.next.com j - 1) + i) 0)) = giftBytes κ K g := by
    have hj := Records.Typed.mem_everyone.1 hj
    obtain ⟨ct, secret, e, l₁, l₂, el⟩ := hL _ (S.sizes (S.mem.1 hj)).2.2
    have pad : (ora κ gt gp v c sl wl sign).givePad secret x.batch.sid x.me (num t.duty.next.com j) r.view ct =
        nth (gt (.give (keyOf secret) ct B.sid V (num t.com t.party) (num t.duty.next.com j))) := by
      rw [← seen_give (gp := gp) _ _ (b.who.lt _) (S.lt _) V l₁, bytesOf_keyOf l₂, h.sid, view, b.me.1]; rfl
    refine ⟨(ct, fun k => (Reshare.slice (Reshare.gifts t.duty.next.com t.s1 τ) j).getD k 0 +
      nth (gt (.give (keyOf secret) ct B.sid V (num t.com t.party) (num t.duty.next.com j))) k), ?_, ?_, ?_⟩
    · rw [hq, parcelsOf, if_pos hj, S.keys hj, el]
    · exact seen_digest rfl l₁ (by simp only [giftBytes, List.length_append, l₁, pack_length, List.length_ofFn, packedLen]; norm_num)
    · rw [e, Option.elim_some]
      dsimp only
      rw [pad]
      refine congrArg (ct ++ pack ·) (List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun i hi _ => ?_)
      have hi : i < 1280 := by simpa only [List.length_map, List.length_range] using hi
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, add_comm,
        show c'.all = upTo c'.keys.length from rfl, getD_gifts (S.mem.1 hj) _ _ hi]
  refine ⟨e₂, len, ?_⟩
  rw [gifts_relaid S.all, ← e₂, ← b.name.1, ← view, Member.give, ht, Option.elim_some]
  have all : (c'.all.map fun j => (linkTo (ora κ gt gp v c sl wl sign) x.link (c'.linkKey j)).elim [] fun (ct, secret) =>
      ct ++ pack ((List.range 1280).map fun i => (ora κ gt gp v c sl wl sign).givePad secret x.batch.sid x.me j r.view ct i +
        (c'.all.flatMap (gift t.duty.next.com.f t.s1 τ)).getD (1280 * (j - 1) + i) 0)) =
      (everyone t.duty.next.com).map fun j => (q j).elim [] (giftBytes κ K) := by
    conv_lhs => arg 2; rw [← S.all]
    rw [List.map_map]
    exact List.map_congr_left fun j hj => let ⟨_, a, _, e⟩ := one j hj; e.trans (by rw [a]; rfl)
  have dig : ((everyone t.duty.next.com).map fun j => (q j).elim [] (giftBytes κ K)).flatMap ((ora κ gt gp v c sl wl sign).digest 23) =
      ((digestsOf gt t q).map digestBytes).flatten := by
    rw [digestsOf, List.map_map, List.flatMap_map, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun j hj => let ⟨_, a, e, _⟩ := one j hj; by rw [Function.comp, a]; exact e)
  dsimp only
  rw [all, dig, List.flatMap_def (l := everyone _), show x.task.name (ora κ gt gp v c sl wl sign) = x.task.name (seen κ gt gp) from rfl,
    show (ora κ gt gp v c sl wl sign).digest = (seen κ gt gp).digest from rfl, useText]
end Gyre.Party.Many
