import Gyre.Party.Many.Proof.DeliverStartSign
/-! # The first message: the translator reads the batch as the code does -/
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

theorem Gives.pure' {a a' : α} (e : a = a') : Gives gt gp z H E sign (Pure.pure a) w a' w := e ▸ .pure a
theorem Gives.objectionsT (c : Committee) (within b i) : Gives gt gp z H E sign (objectionsT κ K wd c within b i) w
    (objections (seen κ gt gp) c within b i) w := by
  refine (Gives.mapM fun r _ => Gives.dig _ _).bind ?_
  unfold objections
  dsimp only
  generalize (List.range ((b.length - i) / (2 + sigBytes))).map (fun k => cut b (i + k * (2 + sigBytes)) (2 + sigBytes)) = l
  refine Gives.pure' (if_congr ?_ rfl rfl)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [List.forall_mem_iff_forall_getElem]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [List.getD_eq_getElem l _ hk, List.getD_eq_getElem (l.map _) _ (by simpa using hk), List.getElem_map]
  rfl
theorem Gives.batchT (x : Task) (b) :
    Gives gt gp z H E sign (batchT κ K wd x (x.name (seen κ gt gp)) b) w (batchOf (seen κ gt gp) x b) w := by
  unfold Many.batchT batchOf
  rcases parties b 0 x.who.all with _ | listed
  · exact .pure _
  refine (Gives.objectionsT ..).bind ?_
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases objections _ x.who listed b _ with _ | objs
  · exact .pure _
  refine (Gives.mapM fun r _ => Gives.dig _ _).bind ?_
  simp only [Option.bind_some]
  have e : ∀ (P : ℕ → Bytes → Prop) (f : ℕ → Bytes), (∀ k < listed.length, P k (((List.range listed.length).map f).getD k [])) ↔
      ∀ k < listed.length, P k (f k) := fun P f => forall₂_congr fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  split_ifs with q q' q'
  · exact (Gives.dig _ _).bind (.pure _)
  · exact absurd ⟨q.1, q.2.1, (e (fun k d => _ ∧ Bridge.Committee.sig κ x.who _ _ d _) _).1 q.2.2⟩ q'
  · exact absurd ⟨q'.1, q'.2.1, (e (fun k d => _ ∧ Bridge.Committee.sig κ x.who _ _ d _) _).2 q'.2.2⟩ q
  · exact .pure _

/-! ## The same list with typed values -/
variable {r : Record p (primitives p κ K)} {bk : Book p.N (primitives p κ K)}
theorem Seated.numbered {pub} (S : Seated gt gp pub c r) : Numbered c r.com := ⟨S.ok, fun _ => S.mem.2, fun _ ha => let ⟨j, _, e⟩ := S.onto ha; ⟨j, e⟩⟩
/-- A signature of a member that passes on bytes passes the typed check. -/
theorem Seated.passes (S : Seated gt gp z.public c r) {j : Party p} (hj : j ∈ r.com.members) (u : Use) (e : Digest) (σ : Bytes)
    (h : c.signed (seen κ gt gp) (num r.com j) (useText u) (digestBytes e) σ) : evC gt z bk (Records.Typed.checked enc r j u e (some σ)) := by
  show evC gt z bk (if j ∈ p.C then _ else _)
  split_ifs with q
  · exact ⟨_, S.vk hj, h.2⟩
  · have := h.2
    rw [S.honest hj q] at this
    exact (if_neg q).mpr this
variable {x : Task} {b : Bytes} {B : Batch} (S : Seated gt gp z.public x.who r) (h : batchOf (seen κ gt gp) x b = some B)
  {task : Digest} (ht : x.name (seen κ gt gp) = digestBytes task)
include S h ht
theorem vetted_true : evC gt z bk (Records.Typed.vetted enc r task (hellosOf κ K r.com B b) (helloSigs κ K r.com B b) (objectionSigs κ K r.com B b)) := by
  simp only [Records.Typed.vetted, evC_bind, evC_each, evC_pure]
  refine ⟨fun l => ?_, fun l i => ?_⟩
  · by_cases hl : num r.com l ∈ B.listed
    · obtain ⟨d, e, q₁, q₂, -, q₄⟩ := hello_at (κ := κ) (K := K) h hl
      have hk := List.idxOf_lt_length_iff.2 hl
      have s := ((batchOf_some h).2.2.2.2.1 _ hk).2
      have text : ∀ e : Bytes, e.length = kemBytes → (seen κ gt gp).digest 12 (digestBytes task ++ byte (num r.com l) :: (digestBytes d ++ e)) =
          digestBytes (gt (.hash (.hello task (num r.com l) d e))) := fun e q => seen_digest
        (congrArg (fun u => some (Label.digest, byte 12 :: u)) (List.append_assoc ..)) ⟨(S.small l).trans_lt (by decide), q⟩ (by simp [q, kemBytes])
      rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf, q₂, ht, helloText] at s
      erw [text e q₄] at s
      rw [q₁, helloSigs, if_pos hl, Option.elim_some, Records.Typed.signedBy, evC_bind]
      exact S.passes (listed_member h S.numbered hl) .hello _ _ s
    · rw [show hellosOf κ K r.com B b l = none from if_neg hl]; trivial
  · by_cases ho : (num r.com l, num r.com i) ∈ B.objections
    · have hk := List.idxOf_lt_length_iff.2 ho
      obtain ⟨-, q₁, q₂, q₃, s⟩ := (records_some (batchOf_some h).2.1).2.2 _ hk
      rw [List.getElem_idxOf] at q₁ q₂ q₃ s
      have ml := listed_member h S.numbered q₂; have mi := listed_member h S.numbered q₃
      have k₁ := (S.sizes (S.mem.1 ml)).2.1; have k₂ := (S.sizes (S.mem.1 mi)).1
      rw [objectionText, seen_digest (x := .objection (r.keys l) (r.vk i)) (by rw [S.keys ml, S.vk mi]; rfl)
        (by rw [S.keys ml, S.vk mi]; exact ⟨k₁, fun _ q => Option.some.inj q ▸ k₂⟩)
        (by simp only [List.length_append, k₁, k₂, kemBytes]; norm_num)] at s
      rw [objectionSigs, if_pos ho, Option.elim_some, evC_map, Records.Typed.signedBy, evC_bind]
      exact ⟨S.passes ml .objection _ _ s, fun e => q₁ (congrArg (num r.com) e), hellos_isSome.2 q₂, hellos_isSome.2 q₃⟩
    · rw [show objectionSigs κ K r.com B b l i = none from if_neg ho]; trivial
theorem sid_eq (hb : b.length < 2 ^ 62) :
    B.sid = digestBytes (gt (.hash (.list task (hellos r.com (hellosOf κ K r.com B b)) (pairs r.com (objectionSet κ K r.com B b))))) := by
  obtain ⟨q₁, q₂, q₃⟩ := list_raw (κ := κ) (K := K) h S.numbered wd task hb
  rw [(batchOf_some h).2.2.2.2.2.1, ht]
  exact seen_digest q₁ q₂ q₃
end Gyre.Party.Many
