import Refine.Gyre.Main
import Refine.Gyre.Witness.Signed
import Gyre.Party.Proof.Lists
import Gyre.Party.Witness.Naming
/-! # Witnesses and control for the claim on naming, on the code -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical Polynomial Naming
/-- In the first round, a reply of one byte from party 4 makes the specification mark it. -/
theorem marked (w : Naming.World) (f : w.Fine) (names : ∀ k a i l, (w.O.keyName k a i l).length = 64) {c : Lead} {xs}
    (ms : w.Meets c xs)
    (md : c.mode = .dealing) (hl : c.batch.listed = [1, 2, 3, 4]) (sv : c.served = [1, 2, 3, 4]) (l1 : c.log.length = 1) (sd : c.side = .none)
    (tk : 0 < c.task.who.T) (aw : ∀ k, c.away.getD k false = false) (ll : c.book.lied.length = 4) (hC : 4 ∈ w.C) :
    (w.incoming c [(4, some [0])]).2.Straight w.O w.C ∧ (w.incoming c [(4, some [0])]).2.book.lied.getD 3 false = true := by
  obtain ⟨P, f', o | ⟨M, A, inv⟩⟩ := meets_live f.1 f.2 f.links f.dec ms
  · cases md.symm.trans o
  have sb := sorted_by (O := w.O) c (arranged c [(4, some [0])])
  have hF := inv.shape.tidy.toFirm
  have ar : arranged c [(4, some [0])] = [(1, none), (2, none), (3, none), (4, some [0])] := by rw [arranged, sv]; rfl
  set s := c.sort w.O (arranged c [(4, some [0])])
  have no (y) (hy : y ∈ s.1) : ¬ s.2.Dealt w.O y.1 y.2 := fun q => by
    obtain ⟨n, z, hz, e⟩ := sb.bodies y hy
    have := q.1
    rw [ar] at hz; rw [← e] at n this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp at n this
  have four : (4, [0]) ∈ s.1 := by
    obtain ⟨r₁, sub, e1, e2⟩ := (notes_sort hF (r := arranged c [(4, some [0])]) (arranged_fst c _ ▸ hF.served) (i := 4) (by decide)).2 (some [0])
      (by rw [ar]; simp)
    have b1 := sorted_by (O := w.O) c r₁
    have := notes_answer (hF.noted b1.noted (((arranged_fst c _ ▸ (served_members hF (by rw [sd]; nofun)).1).sub (sub.map _)).sub b1.lacking))
      (i := 4) (by rw [b1.noted.rest]; show 4 ∈ c.batch.listed; rw [hl]; decide) (o := some [0]) e1 nofun (by decide) (fun q => nomatch q.1) (aw _)
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (show [0] ∈ (notes s 4).said from (e2.trans this).symm ▸ List.mem_singleton.2 rfl)
    obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
    rwa [← e, ← of_decide_eq_true y2]
  have e : (w.incoming c [(4, some [0])]).2 = (s.2.name ((s.1.filter fun x => ¬ s.2.Dealt w.O x.1 x.2).map (·.1))).fail.2 := by
    have m : s.2.mode = .dealing := by rw [sb.noted.rest]; exact md
    have v : s.2.side = .none := by rw [sb.noted.rest]; exact sd
    have k : s.2.lacking = [] := by_contra fun q => by
      obtain ⟨e, he, hh⟩ := sb.first q
      obtain ⟨e', he', hh', -⟩ := hF.start
      rw [l1] at he; cases Option.some.inj (he.symm.trans he'); exact hh hh'
    rw [incoming_eq, if_neg fun q : Waits c => (nomatch md.symm.trans q.1), if_neg (by rw [md]; nofun), if_neg (by rw [sd]; nofun)]
    show (if s.2.side = _ then _ else if s.2.side = _ ∧ Short s.2 _ then _ else Party.dispatch _ _ _ _ _ _ s.2 s.1 : Event × Lead).2 = _
    rw [if_neg (by rw [v]; nofun), if_neg fun q => q.2.2.1 k, Party.dispatch, m]
    refine congrArg Prod.snd (if_pos (.inl ?_))
    refine (congrArg List.length (List.filter_eq_nil_iff.2 fun y hy q => no y hy (of_decide_eq_true q))).trans_lt ?_
    show 0 < s.2.task.who.T
    rw [sb.noted.rest]; exact tk
  rw [e]
  refine ⟨fun j _ _ => ⟨0, fun _ => by simp, fun i _ _ k hk => ?_⟩,
    marks_mem _ _ (i := 4) (List.mem_map_of_mem (List.mem_filter.2 ⟨four, decide_eq_true (no _ four)⟩)) (by rw [sb.noted.lengths.1, ll]; decide)⟩
  have := congrArg List.length hk.2
  rw [names, Lead.brought, show (Lead.fail (Lead.name _ _)).2.log[1]? = none from List.getElem?_eq_none (sb.noted.length.trans l1).le] at this
  simp [cut] at this
/-- The reply to the list is a dealing. -/
theorem first_reply {O H E Ends} (K : Cast) {i y h b w} (j : join O (K.me i) K.x i (K.link i) none (K.fresh i) = some (y, h))
    (hB : batchOf O K.x b = some K.B) (hb : (1 :: b).length < 2 ^ 32)
    (hw : let r := { y with stored := none }.step O H E Ends (some (K.me i)) (framed 0 (1 :: b)); r.2.stored.elim r.1.toOption (some ·.2) = some w) :
    ∃ coins what post, w = 1 :: (K.deal O i).header ++ { K.me i with fresh := coins }.sign O "gyre/header" (O.digest 14 what) ++ post := by
  obtain ⟨-, j⟩ := Option.ite_none_right_eq_some.1 j
  cases j
  obtain ⟨n, hn⟩ : ∃ n, (framed 0 (1 :: b)).length = n + 1 := ⟨7 + (1 :: b).length, by rw [length_framed]; omega⟩
  have ne : framed 0 (1 :: b) ≠ [] := fun e => by rw [e] at hn; cases hn
  simp only [Member.step, hn, if_neg ne] at hw
  rw [← List.append_nil (framed 0 (1 :: b)), frames_frame n _ [] (by decide) (List.cons_ne_nil _ _) hb, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)] at hw
  simp only [Option.map_some, List.headD_cons, List.tail_cons, Member.handle, Member.start, hB] at hw
  change (match (match (if _ then _ else _ : Reply) with | .ok (reply, y) => _ | .error e => _ : Except Abort Bytes × Member) with
    | (.error .tooFew, y) | (.error .notApproved, y) => _ | y => y : Except Abort Bytes × Member).2.stored.elim _ _ = _ at hw
  split_ifs at hw <;> first
    | exact absurd (show (none : Option Bytes) = some w from hw) nofun
    | (simp only [pure, Except.pure, frames_nil] at hw; exact ⟨_, _, _, (Option.some.inj hw).symm⟩)
theorem cut_in (a z c : Bytes) {k n : ℕ} (h : k + n ≤ z.length) : cut (a ++ z ++ c) (a.length + k) n = Fips204.part z k n := by
  rw [cut, List.append_assoc, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]; rfl
end Gyre.Party.Witness

namespace Fips204
/-- A signature of ML-DSA-87 with zeros in the first polynomial of its response does not verify. -/
theorem zeros_refused (X b pk M ctx) {σ : List (Fin 256)} (hσ : part σ 64 640 = List.replicate 640 0) :
    verify ml87 X b pk M σ ctx ≠ some (some true) := by
  have z : ¬ norm (sigDecode ml87 σ).2.1 < ml87.gamma1 - ml87.beta := by
    have bits : bitsToInteger (part (bytesToBits (part σ 64 640)) 0 20) = 0 := by
      rewrite [hσ, bitsToInteger_fun, bytesToBits_fun]; decide +kernel
    rw [norm_lt _ (by decide)]
    intro h
    have := h ⟨0, by decide⟩ 0
    have c : bitlen (ml87.gamma1 - 1 + ml87.gamma1) = 20 := by decide +kernel
    have m : 32 * (1 + bitlen (ml87.gamma1 - 1)) = 640 := by decide +kernel
    have l : ml87.lambda / 4 = 64 := by decide
    simp only [sigDecode, bitUnpack, Fin.getElem_fin, Vector.getElem_ofFn, c, m, l, Nat.mul_zero, Nat.add_zero, Fin.val_zero, Nat.zero_mul, bits] at this
    revert this; decide
  intro h
  unfold verify at h
  split_ifs at h
  · cases h
  unfold verifyInternal verifyMu at h
  generalize sigDecode ml87 σ = s at h z
  obtain ⟨ct, zz, hh⟩ := s
  simp only [] at h z
  split_ifs at h
  · cases h
  cases hh with
  | none => cases h
  | some hh =>
    cases e1 : expandA ml87 X b (pkDecode ml87 pk).1 with
    | none => simp [e1] at h
    | some A =>
      cases e2 : sampleInBall ml87 X b ct with
      | none => simp [e1, e2] at h
      | some c => simp [e1, e2] at h; exact z h.1
end Fips204

namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Witness _root_.Gyre.Party.Naming

/-- Each delivery to an honest process has an answer, for a caller that holds no share and passes the identity that the task lists. -/
theorem enabled [gyre.Ext] {O : Oracles} {R} (S : Simulates O R) {id m y} (b : Slice U8) (h : R true m y) (hl : y.Lists (identity id [])) :
    let r := y.step O H E Ends (some (identity id [])) (bytes b.val)
    ∃ (v : Option (alloc.vec.Vec U8)) (m' : member.Member), v.map (bytes ·.val) = r.2.stored.elim r.1.toOption (some ·.2) ∧
      Refine.Gyre.Naming.Answered id m b (v.map (bytes ·.val)) m' := by
  obtain ⟨⟨r, m₁⟩, e1, h0, h1⟩ := WP.spec_imp_exists (S.step true m y (some id) b h nofun)
  rw [Option.map_some, stepOwn_some hl] at h0 h1
  obtain ⟨⟨s, m'⟩, e2, h2, -⟩ := WP.spec_imp_exists (S.take true m₁ _ none none h1 .none)
  have h2 : Option.Rel (fun a b => ShareIs a.1 b.1 ∧ bytes a.2.val = b.2) s (y.step O H E Ends (some (identity id [])) (bytes b.val)).2.stored := h2
  have h0 : outcome (bytes ·.val) r = (y.step O H E Ends (some (identity id [])) (bytes b.val)).1 := h0
  refine ⟨s.elim (match r with | .Ok v => some v | .Err _ => none) (some ·.2), m', ?_, r, m₁, _, s, e1, .inr ⟨none, none, rfl, .none⟩, e2, by cases s <;> cases r <;> rfl⟩
  generalize Member.stored _ = w at h2
  cases h2 with
  | none => rw [← h0]; cases r <;> rfl
  | some e => exact congrArg some e.2
/-- For a key pair from KeyGen, `Verified` fails only where the signer has failed, and zeros stand in the place of a signature. -/
theorem verified [gyre.Ext] {O : Oracles} (A : Answers O) (x : Task) (me : ℕ → Identity) (i : ℕ) (ξ b : Bytes)
    (k : Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ξ = some (x.who.keys.getD (i - 1) [], (me i).sk))
    (nz : ∀ a, Prefaces x a → ¬ a ++ zeros 4627 <+: b) : Verified O x me i b := by
  intro coins purpose what a _ _ ha hin
  have C := Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used (x.who.keys.getD (i - 1) []) (me i).sk
  obtain ⟨-, l, p⟩ := C.1 ξ k
  simp only [Identity.sign, A.sign, l, if_true] at hin ⊢
  rw [Committee.signed, A.verify]
  generalize e : Fips204.sign Fips204.ml87 Fips204.real Mldsa.used (me i).sk what (text purpose) _ = o at hin ⊢
  rcases o with _ | _ | s
  · exact absurd hin (nz a ha)
  · exact absurd hin (nz a ha)
  · exact (C.2 l p _ _ _ [] s).2.2.1 e
/-- With ML-DSA-87 identities, three honest members of the code join a key generation at 3 of 4 under the premises of the claim, and
the coordinator of the code marks the corrupt fourth party when it sends one byte in place of a dealing. With four honest members, the
coordinator collects their dealings, whose signatures verify, and sends the test. -/
theorem names (hW : Words64) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧ Whole O ∧ ∃ x me link fresh, [4].length ≤ x.who.f ∧
    (∀ C, Connects O C x (Run.seeds link)) ∧ ∀ dec, (∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 →
      Decodes f n l (dec f n l)) → (∃ c xs d ys replies e c' d', Refine.Gyre.Naming.Reached O dec [4] x me link fresh c xs d ys ∧ (∀ i ∈ [1, 2, 3], (xs i).isSome) ∧
      c.book.lied.val.getD 3 false = false ∧ (replies.val.map fun a => (a.1.val, a.2.map (bytes ·.val))) = [(4, some [0])] ∧
      coordinator.Coordinator.incoming c replies = .ok (e, c') ∧ Refine.Gyre.Naming.Reached O dec [4] x me link fresh c' xs d' ys ∧
      c'.book.lied.val.getD 3 false = true) ∧
      ∃ c xs d ys, Refine.Gyre.Naming.Reached O dec [] x me link fresh c xs d ys ∧ d.mode = .running ∧ d.members = [1, 2, 3, 4] := by
  obtain ⟨vk, sk, h⟩ := signers
  let τ : ℕ → Fq := 0
  let x : Task := ⟨.keygen, board τ vk sk, none, 0, 0, false, none⟩
  have v : x.Valid (field τ) := ⟨board_valid τ h, by simp [x], by simp [x], by simp [x], by simp [x], fun _ => ⟨rfl, rfl⟩, nofun⟩
  let X₀ := calls (field τ)
  have hA : Answers (field τ) := answers stock_ok (table τ)
  obtain ⟨R, S⟩ := Main.members _ hW hA
  obtain ⟨dec₀, hd₀, L, K⟩ := Main.coordinates _ hW hA
  have whole : Whole (field τ) := ⟨sound' τ, fun _ _ _ _ => by
    simp only [oracles]; split_ifs; exacts [signed_length .., List.length_replicate], fun _ _ _ _ => ⟨_, _, rfl, List.length_replicate⟩⟩
  have con (C) : Connects (field τ) C x link := fun _ _ _ _ _ _ _ _ e => by cases e; rfl
  choose me eme using held_who h
  choose lk el using fun i => held_array 64#usize (link i) (List.length_ofFn ..)
  choose fr ef using fun i => held_array 64#usize (fresh i) (List.length_ofFn ..)
  have e1 : Run.ids me = who vk sk := funext eme
  have e2 : Run.seeds lk = link := funext el
  have e3 : Run.seeds fr = fresh := funext ef
  obtain ⟨task, ht, -⟩ := held_task x v ⟨List.length_replicate, List.length_replicate, List.length_replicate⟩ nofun (by simp [x]) none .none
  obtain ⟨d, ys, st, hl, -⟩ := _root_.Gyre.Party.generates (H := H) (E := E) (Ends := Ends) (dec := Party.Witness.decoder) (assemble := assemble) x _ link fresh _ (sound' τ) Party.Witness.keeps rfl
    (committed' τ h rfl v)
  replace hl : d.batch.listed = [1, 2, 3, 4] := hl
  have ld := start_lead st
  have joins : ∀ i, ∃ a : Option (member.Member × alloc.vec.Vec U8), i ∈ upTo 4 → ∃ b ∈ a, ∃ u : U32, u.val = i ∧
      member.Member.join (me i) task u (lk i) .Nothing (fr i) = .ok a ∧ join (field τ) (who vk sk i) x i (link i) none (fresh i) = some (ys i, bytes b.2.val) ∧ R true b.1 (ys i) := fun i => by
    by_cases hi : i ∈ upTo 4; swap
    · exact ⟨none, fun q => absurd q hi⟩
    obtain ⟨u, rfl⟩ := held_u32 i (by have := (mem_upTo.1 hi).2; omega)
    obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (S.join (me u.val) task x u (lk u.val) none none (fr u.val) ht .none)
    obtain ⟨y, q, ey⟩ := start_member st hi
    rw [eme, el, ef, joinOwn_none, q] at hr
    cases hr with | @some b _ p => exact ⟨_, fun _ => ⟨b, rfl, u, rfl, er, by rw [q, ey, p.2], ey ▸ p.1⟩⟩
  choose y hy using joins
  obtain ⟨rc, -, hrc⟩ := WP.spec_imp_exists (((Main.records _ hW hA).2.2.2.1 task.committee ht.small.1).2.2 (ht.who ▸ v.1))
  obtain ⟨b, eb, named, bound, hb⟩ := WP.spec_imp_exists ((Main.books _ hW hA).1 rc 4#usize task.committee.f (by decide))
  have bk : book b = ⟨x.who.all.map fun _ => false, x.who.all.map fun _ => false, x.who.all.map fun _ => false, []⟩ := hb
  obtain ⟨hs, ehs⟩ := Run.vec_of ((upTo 4).map fun i => (y i).map (·.2)) (by have := @usize_big; simp [upTo]; omega)
  have hel : hs.deref.val.map (·.map (bytes ·.val)) = x.who.all.map fun i => (join (field τ) (who vk sk i) x i (link i) none (fresh i)).map (·.2) := by
    rw [deref_val, ehs, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨a, ea, -, -, -, q, -⟩ := hy i hi
    simp only [Function.comp_def, q, Option.mem_def.1 ea, Option.map_some]
  have fair (C) : (book b).Fair C x := bk ▸ ⟨⟨rfl, rfl, rfl, nofun, .nil⟩, fun i _ _ => getD_const .., nofun⟩
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (K.new task x b hs.deref ht)
  replace hr := hr.1 ⟨by rw [named, hrc, ht.who], by rw [bound, ht.who]; rfl, (fair []).1⟩
  rw [bk, hel, ld] at hr
  cases hr with | @some c _ hc =>
  let ys' (i : ℕ) := ((join (field τ) (who vk sk i) x i (link i) none (fresh i)).map (·.1)).getD (ys i)
  have first (C dec) : Refine.Gyre.Naming.Reached (field τ) dec C x me lk fr c (fun i => if i ∈ upTo 4 then (y i).map (·.1) else none) d ys' := by
    refine .start task (fun _ => none) (fun _ => none) 0 b hs.deref _ _ _ _ ht (fun _ _ => .none) (fair C) (fun _ => by simp) nofun
      (fun i _ => ⟨fun _ _ hi => ?_, fun m hm => ?_⟩) er (fun d' hd => ?_) fun i a ha => ?_
    · obtain ⟨a, ea, -⟩ := hy i hi
      simp only [show i ∈ upTo 4 from hi, if_true, Option.mem_def.1 ea]; rfl
    · split_ifs at hm with hi; swap
      · cases hm
      obtain ⟨a, ea, u, eu, j, -⟩ := hy i hi
      rw [Option.mem_def.1 ea] at hm j
      cases hm
      refine ⟨u, a.2, eu, j, fun z hz => ?_⟩
      rw [deref_val, ehs, Party.Witness.getD_upTo _ hi, Option.mem_def.1 ea] at hz
      exact (Option.some.inj hz).symm
    · rw [bk, hel, ld] at hd; exact Option.some.inj hd
    · rw [e1, e2, e3] at ha; simp only [ys', Option.mem_def.1 ha, Option.map_some, Option.getD_some]
  have ms (dec) : Meets (field τ) H E Ends dec assemble [4] x (who vk sk) link fresh d ys' :=
    .start (fun _ => none) 0 _ _ _ _ ld (bk ▸ fair [4]) (fun _ => by simp) nofun fun i hi _ g hg => by
      obtain ⟨a, -, -, -, -, q, -⟩ := hy i hi
      rw [show x.who.all = upTo 4 from rfl, Party.Witness.getD_upTo _ (n := 4) hi, q] at hg
      cases hg
      simp only [ys', q, Option.map_some, Option.getD_some]
  obtain ⟨P, -, o | ⟨M, A, inv⟩⟩ := meets_live (w := ⟨field τ, H, E, Ends, dec₀, assemble, [4], x, who vk sk, link, fresh, 0⟩) whole le_rfl (con _) hd₀ (ms dec₀)
  all_goals obtain ⟨-, L', B, -, fit, hB, ed⟩ := lead_some ld
  · rw [ed] at o; cases o
  have eL : L' = [1, 2, 3, 4] := by subst ed; exact ((inv.shape.tidy.live nofun).2.2.2.1.1 rfl).1.2.1.trans hl
  subst eL
  have ln : (opening ⟨x.who.all.map fun _ => false, x.who.all.map fun _ => false, x.who.all.map fun _ => false, []⟩
      (x.who.all.map fun i => (join (field τ) (who vk sk i) x i (link i) none (fresh i)).map (·.2)) [1, 2, 3, 4]).length = 25041 := by
    generalize List.map (fun i => Option.map _ (join _ _ _ i _ _ _)) x.who.all = hs at fit ⊢
    have := length_flat (F := fun i => (hs.getD (i - 1) none).getD []) (s := helloHead + sigBytes) fun i hi =>
      let ⟨_, _, _, b, hb, e, _⟩ := fit i hi; by rw [Option.mem_def.1 hb]; exact e
    simp only [opening, List.append_nil, List.length_append, this, length_putParties, List.filter_nil, List.flatten_nil]
    decide
  have lg : ∃ z : Bytes, z.length = 25042 ∧ d.log.map (fun e => (e.common, e.own)) = [(z, [])] ∧ d.book.objections = [] :=
    ⟨1 :: _, by rw [List.length_cons, ln], by rw [ed]; rfl, by rw [ed]; rfl⟩
  obtain ⟨z, lz, lg, ob⟩ := lg
  have l1 : d.log.length = 1 := by simpa using congrArg List.length lg
  have one : ∀ e ∈ d.log, e.common = z ∧ e.own = [] := fun e he => by
    have := List.mem_map_of_mem (f := fun e : Party.Entry => (e.common, e.own)) he
    rw [lg, List.mem_singleton] at this; exact Prod.mk.inj this
  have framed : d.Framed := ⟨by rw [l1]; decide, fun e he k => by rw [(one e he).1, (one e he).2, List.getD_nil, List.append_nil, lz]; decide⟩
  have room : Room d := ⟨by
    obtain ⟨e, he⟩ := List.length_eq_one_iff.1 l1
    have := one e (he ▸ List.mem_singleton.2 rfl)
    simp [he, this.1, this.2, lz], by rw [ob]; decide⟩
  have sv : d.served = [1, 2, 3, 4] := by
    rw [ed]; exact List.filter_eq_self.2 fun i _ => decide_eq_true ⟨.inl rfl, fun q => Bool.false_ne_true ((getD_const ..).symm.trans q),
      fun q => Bool.false_ne_true ((getD_const ..).symm.trans q)⟩
  have md : d.mode = .dealing := by rw [ed]; rfl
  have mark (dec) (hd : ∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 → Decodes f n l (dec f n l)) :=
    Party.Witness.marked ⟨field τ, H, E, Ends, dec, assemble, [4], x, who vk sk, link, fresh, 0⟩ ⟨whole, le_rfl, con _, fun _ => by simp, hd⟩
    (fun _ _ _ _ => List.length_ofFn ..) (ms dec) md hl sv l1 (by rw [ed]; rfl) (by rw [ed]; show 0 < 3; decide)
    (fun k => by rw [ed]; exact getD_const ..) (by rw [ed]; rfl) (List.mem_singleton.2 rfl)
  obtain ⟨out, eo, ho⟩ := WP.spec_imp_exists (K.outgoing c d hc room)
  obtain ⟨bad, ebad⟩ := held_vec [0] (by have := @usize_big; simp; omega)
  obtain ⟨rp, erp⟩ := Run.vec_of [(4#u32, some bad)] (by have := @usize_big; simp; omega)
  have short : ∀ a ∈ rp.val, ∀ b ∈ a.2, b.val.length < 2 ^ 40 := by
    rw [erp]; rintro a ha b hb
    obtain rfl := List.mem_singleton.1 ha
    cases hb
    have := congrArg List.length ebad; simp [Rust.bytes] at this; omega
  have ers : [(4, some [0])] = rp.val.map fun a => (a.1.val, a.2.map (bytes ·.val)) := by rw [erp]; simp [ebad]
  obtain ⟨⟨ev, c'⟩, ei, -, hc'⟩ := WP.spec_imp_exists (K.incoming c d rp hc room short)
  rw [← ers] at hc'
  refine ⟨X₀, _, hA, whole, x, me, lk, fr, le_rfl, e2 ▸ con, fun dec hd => ⟨⟨c, _, d, ys', rp, ev, c', _, first _ dec, fun i hi => ?_, ?_, ers.symm, ei,
    .collect out rp _ _ _ ev c' (first _ dec) framed room eo short ers (fun i hi => .inl ⟨rfl, rfl, fun b hb => absurd ?_ hi⟩)
      (fun _ => (mark dec hd).1) (fun s => ?_) ei, ?_⟩, ?_⟩⟩
  · have hi' : i ∈ upTo 4 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> decide
    obtain ⟨a, ea, -⟩ := hy i hi'
    simp only [hi', if_true, Option.mem_def.1 ea]; rfl
  · have := congrArg (·.lied.getD 3 false) (K.noted c d hc).1
    rw [ed] at this; exact this
  · exact List.mem_singleton.2 (Prod.mk.inj (List.mem_singleton.1 hb)).1
  · rw [ed] at s; cases s
  · exact (congrArg (·.lied.getD 3 false) (K.noted c' _ hc').1).trans (mark dec₀ hd₀).2
  obtain ⟨d₁, ys₁, st₁, -, hK, -, go⟩ := _root_.Gyre.Party.start_step (fresh := fresh) (H := H) (E := E) (Ends := Ends) (dec := dec) (assemble := assemble)
    (sound' τ) (committed' τ h rfl v) (fun _ => none) (fun _ => 0) fun _ => ⟨rfl, rfl⟩
  obtain ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj (st₁.symm.trans st))
  subst d₁ ys₁
  obtain ⟨⟨v', g, e⟩, p1, p2, -⟩ := pair_keygen E _ (tapePoly_low hK)
  obtain ⟨d', ys₂, r, ready, -⟩ := go (.sum v' g) (.inl ⟨_, _, rfl⟩) (fun i hi => works' τ h rfl (show i ∈ [1, 2, 3, 4] from hl ▸ hi) (by simp) _ _)
    (by rw [← e]; exact p1) fun i _ => by rw [← e]; exact p2 i
  have m' := ready.mode
  have d4 : d'.members = [1, 2, 3, 4] := ready.calm.members.trans hl
  clear ready go p1 p2 e
  unfold Party.round at r
  extract_lets outs go got replies w at r
  split at r
  swap; · cases r; cases md.symm.trans m'
  rename_i takes
  obtain ⟨-, rfl, -⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using r
  have eB : d.batch = B := by rw [ed]; rfl
  have F := fit_of (w := ⟨field τ, H, E, Ends, dec, assemble, [], x, who vk sk, link, fresh, 0⟩) ⟨whole, Nat.zero_le _, con _, fun _ => by simp, hd⟩ v hB
  have per (i : ℕ) : ∃ z : Option (alloc.vec.Vec U8) × Option member.Member × Member, z.1.map (bytes ·.val) = got i ∧
      ((z.2.1 = (if i ∈ upTo 4 then (y i).map (·.1) else none) ∧ z.2.2 = ys' i ∧ got i = none) ∨ ∃ a ∈ out.val, a.1.val = i ∧
        ∃ m ∈ (if i ∈ upTo 4 then (y i).map (·.1) else none), ∃ m', Refine.Gyre.Naming.Answered (me i) m a.2.deref (got i) m' ∧ z.2.1 = some m' ∧
        z.2.2 = (Party.respond (field τ) H E Ends (Run.ids me i) (ys' i) (bytes a.2.val)).2 ∧ ∀ b, got i = some b → Verified (field τ) x (Run.ids me) i b) := by
    have fd := Run.find_deliveries out i
    rw [ho] at fd
    cases q : out.val.find? (·.1.val = i) with
    | none => rw [q] at fd; exact ⟨(none, _, _), by simp only [got, go, outs, fd]; rfl, .inl ⟨rfl, rfl, by simp only [got, go, outs, fd]; rfl⟩⟩
    | some a =>
      rw [q] at fd
      have ai : a.1.val = i := by simpa using List.find?_some q
      have mem := List.mem_of_find?_eq_some fd
      rw [Lead.outgoing, if_neg (by rw [ed]; exact Bool.false_ne_true), sv] at mem
      obtain ⟨j, hj, ej⟩ := List.mem_map.1 mem
      obtain ⟨j1, j2⟩ := Prod.mk.inj ej
      subst ai; subst j1
      obtain ⟨p, ep, -, -, -, jn, hR⟩ := hy _ (show a.1.val ∈ upTo 4 from hj)
      have sn : (ys a.1.val).stored = none := by
        obtain ⟨-, jn⟩ := Option.ite_none_right_eq_some.1 jn
        exact congrArg (·.1.stored) (Option.some.inj jn).symm
      have same : ({ ys a.1.val with stored := none } : Member) = ys a.1.val := by rw [← sn]
      obtain ⟨u, m₂, u1, u2⟩ := enabled S (id := me a.1.val) a.2.deref hR (by rw [eme]; exact lists_join jn)
      have gi : got a.1.val = u.map (bytes ·.val) := by
        rw [u1, deref_val, eme]; simp only [got, go, outs, fd, same]; rfl
      refine ⟨(u, some m₂, _), gi.symm, .inr ⟨a, List.mem_of_find?_eq_some q, rfl, p.1, by
        rw [if_pos (show a.1.val ∈ upTo 4 from hj), Option.mem_def.1 ep]; rfl, m₂, gi ▸ u2, rfl, rfl, fun b hb => ?_⟩⟩
      have fr : bytes a.2.val = Party.framed 0 (1 :: Party.Naming.opening ⟨x.who.all.map fun _ => false, x.who.all.map fun _ => false, x.who.all.map fun _ => false, []⟩
          (x.who.all.map fun i => (join (field τ) (who vk sk i) x i (link i) none (fresh i)).map (·.2)) [1, 2, 3, 4]) := by
        rw [← j2, if_neg (by rw [ed]; exact fun q => Bool.false_ne_true ((getD_const ..).symm.trans q)), l1,
          show d.seen.getD (d.place a.1.val) 0 = 0 by rw [ed]; exact getD_const ..]
        show d.frame 0 _ ++ [] = _
        rw [List.append_nil, frame_eq (by omega), ed]; exact congrArg _ (List.append_nil _)
      obtain ⟨coins, what, post, rfl⟩ := first_reply (H := H) (E := E) (Ends := Ends) ⟨x, B, who vk sk, link, fresh⟩ jn hB ((congrArg (· + 1) ln).trans_lt (by decide))
        (w := b) (by rw [← hb, ← fr]; simp only [got, go, outs, fd]; rfl)
      obtain ⟨ξ, kg⟩ := (h.2 _ hj).1
      rw [e1]
      refine verified hA x _ _ ξ _ (by rw [show x.who = board τ vk sk from rfl, (board_key τ hj).1, kg, who, if_pos (show _ ∈ upTo 4 from hj)]) fun c hc ⟨rest, er⟩ => ?_
      have hd : (Cast.deal (field τ) ⟨x, B, who vk sk, link, fresh⟩ a.1.val).header.length = B.headerLen :=
        F.header (i := a.1.val) (by show _ ∈ B.listed; rw [← eB, hl]; exact hj)
      have ok := signs_text τ h hj (p := "gyre/header") (by simp) coins
      rw [digest_zero] at er
      generalize hσ : Identity.sign (field τ) _ "gyre/header" (zeros 64) = σ at er ok
      have ls : σ.length = 4627 := hσ ▸ sign_len ..
      refine Fips204.zeros_refused _ _ _ _ _ ?_ ((hA.verify ..).1 ok)
      generalize Dealing.header _ = hdr at er hd
      have lh : hdr.length = 256 + packedLen 32 := by rw [hd, Batch.headerLen, (batchOf_facts v hB).2.2.2.1, ← eB, hl]; rfl
      have c1 : c.head? = some 1 ∨ c = [] := by
        cases c with
        | nil => exact .inr rfl
        | cons c0 _ => exact .inl (congrArg some (List.cons.inj er).1)
      obtain ⟨k, k1, k2⟩ : ∃ k, k ≤ 128 ∧ c.length + k = (1 :: hdr).length + 64 := by
        rcases hc with rfl | rfl | ⟨q, -⟩ | ⟨q, -⟩ | ⟨-, m, m1, m2, q⟩
        · simp at c1
        · simp at c1
        · rcases c1 with c1 | rfl; exacts [absurd (c1.symm.trans q) (by decide), nomatch q]
        · rcases c1 with c1 | rfl; exacts [absurd (c1.symm.trans q) (by decide), nomatch q]
        · have m1 : 3 ≤ m := m1
          have m2 : m ≤ 4 := m2
          have q : c.length = 1 + 64 * m + packedLen 32 := q
          exact ⟨320 - 64 * m, by omega, by rw [List.length_cons]; omega⟩
      rw [← cut_in (1 :: hdr) σ post (by omega), ← k2, ← er, cut_in _ _ _ (by rw [zeros, List.length_replicate]; omega)]
      simp only [Fips204.part, zeros, List.drop_replicate, List.take_replicate]
      congr 1; omega
  choose z z1 z2 using per
  obtain ⟨rq, erq⟩ := Run.vec_of (out.val.map fun a => (a.1, (z a.1.val).1)) (by rw [List.length_map]; exact out.property)
  have same : replies = rq.val.map fun a => (a.1.val, a.2.map (bytes ·.val)) := by
    simp only [replies, outs, erq, ← ho, deliveries, List.map_map]
    exact List.map_congr_left fun a _ => congrArg (Prod.mk _) (z1 _).symm
  have brief : ∀ a ∈ rq.val, ∀ b ∈ a.2, b.val.length < 2 ^ 40 := fun a ha b hb => by
    have := takes.2.2 (a.1.val, a.2.map (bytes ·.val)) (same ▸ List.mem_map_of_mem ha)
    rwa [Option.mem_def.1 hb, Option.map_some, Option.getD_some, bytes_length] at this
  obtain ⟨⟨ev₂, c₂⟩, ei₂, -⟩ := WP.spec_imp_exists (K.incoming c d rq hc room brief)
  have mem (i b) (hb : (i, some b) ∈ replies) : got i = some b := by
    obtain ⟨a, -, e⟩ := List.mem_map.1 hb; obtain ⟨rfl, e'⟩ := Prod.mk.inj e; exact e'
  refine ⟨c₂, fun i => (z i).2.1, _, fun i => (z i).2.2, .collect out rq replies _ _ ev₂ c₂ (first _ dec) framed room eo brief same (fun i _ => ?_)
    (fun _ => nofun) (fun _ => nofun) ei₂, m', d4⟩
  rcases z2 i with ⟨a1, a2, a3⟩ | ⟨a, a1, a2, m, a3, m₂, a4, a5, a6, a7⟩
  · exact .inl ⟨a1, a2, fun b hb => nomatch a3.symm.trans (mem i b hb)⟩
  · exact .inr ⟨a, a1, a2, m, a3, _, m₂, a4, a5, a6, fun b hb => ⟨mem i b hb, a7 b (mem i b hb)⟩⟩
end Refine.Gyre.Witness
