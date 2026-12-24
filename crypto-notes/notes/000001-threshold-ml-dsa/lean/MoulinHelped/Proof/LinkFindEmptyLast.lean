import MoulinHelped.Proof.CallFlowBlind
import MoulinHelped.Proof.Findings.AuditRunShow
import MoulinHelped.Proof.LinkFindEmptyEnd
import MoulinHelped.Proof.LinkFindEmptyHold
import MoulinHelped.Proof.LinkFindEmptyOpen
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {g : Fix'} {N : ℕ} {z z' : St G} {l : Link G} {t : Task G} {H : RoundLog G} {i j : Party G} {ω : Ledger G}
  {E : Party G → ℕ} {L : Party G → Link G} {o o₁ : Party G → PartyState G}

variable (k g N) in
def Pinned (l : Link G) (H : RoundLog G) (E : Party G → ℕ) (o₁ : Party G → PartyState G) (z : St G) (guess : Bool) : Prop := ∃ z₁ I,
  Good k g z₁ ∧ Tied z₁.2 ∧ Grown g z₁ z ∧ On z₁.2 z.2 ∧ (l.sid.length = 64 ∧ ∃ f ∈ z₁.2.2.firsts, f.2.1 = I ∧ f.2.2.task = l.task ∧ f.2.2.sid = l.sid) ∧
  (∀ i ∈ l.task.parties ∩ G.corrupt, I.2.1 i = some (.inr (integer (nonceAt H i))) ∧ (nonceAt H i).length = 64) ∧
  (∀ j ∈ l.task.parties \ G.corrupt, ∃ a ∈ (wd z₁.2).runs[E j]?, a.transcript.past ≠ [] ∧ ∀ i ∈ l.task.partners j, (a.own.1.named i).isSome) ∧
  (Guessed' g N z₁.2.2.firsts ((sh z₁.2).disclosed.map (·.1)) l H → guess) ∧
  ∀ i, (o₁ i).streams = (Finding.ownAt z₁.2.1.1 (seen g (sh z₁.2)) l H E i).streams ∧ l.task.receives 1 0 (o₁ i).received = l.task.receives 1 0 (handedAt l.task H i)
theorem Pinned.later {b} (h : Pinned k g N l H E o₁ z b) (gr : Grown g z z') (on : On z.2 z'.2) : Pinned k g N l H E o₁ z' b :=
  let ⟨z₁, I, a, b, c, d, e⟩ := h; ⟨z₁, I, a, b, c.trans gr, d.trans on, e⟩
theorem Pinned.congr {b l' H'} (h : Pinned k g N l H E o₁ z b) (t : l'.task = l.task) (r : l'.sid = l.sid) (n : nonceAt H' = nonceAt H)
    (k1 : H'.octets 1 = H.octets 1) (hd : ∀ i, l.task.receives 1 0 (handedAt l.task H' i) = l.task.receives 1 0 (handedAt l.task H i)) : Pinned k g N l' H' E o₁ z b := by
  obtain ⟨z₁, I, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  have e1 : Finding.keyAt l' = Finding.keyAt l := by funext i j; simp only [Finding.keyAt, Link.ends, t, r]
  have e2 : keyHash' l' H' = keyHash' l H := by funext i j; simp only [keyHash', t, k1]
  have e3 (see) : Finding.arcAt see l' = Finding.arcAt see l := by funext x a b u n; simp only [Finding.arcAt, Link.streamId, t]
  refine ⟨z₁, I, a1, a2, a3, a4, by rwa [t, r], by rwa [t, n], by rwa [t], by simpa only [Guessed', t, e1, e2] using a8, ?_⟩
  intro i; simpa only [Finding.ownAt, t, e1, e2, e3, hd] using a9 i
theorem collided_on (on : On z.2 z'.2) (h : Collided g N z.2.2.firsts) : Collided g N z'.2.2.firsts := h.imp fun _ u => ⟨on.firsts.subset u.1, u.2⟩
variable (F : Facts) (ok : k.Ok) (b : Batch l.task) (hz' : Good k g z') (td' : Tied z'.2) (gr : Grown g z z') (on : On z.2 z'.2)
  (no : ¬ Out g N z' ω) (pin : Pinned k g N l H E o₁ z ω.guess) (cl : Cleaned g l H L z (sh z'.2) o) (ef : ∀ j ∈ l.task.parties \ G.corrupt, E j = (L j).first)
include F ok b hz' td' gr on no pin cl ef
theorem alike (hi : i ∈ l.task.parties) : Sight.Alike l.task i { o i with streams := (o₁ i).streams } (o i) := by
  obtain ⟨z₁, I, g₁, t₁, gr₁, on₁, first, -, runs, ng, own⟩ := pin
  rw [(own i).1]
  simp only [Out, not_or, not_lt] at no
  obtain ⟨ky, hk⟩ := cl.keys
  have old {i j} (m : j ∈ l.task.partners i) : j ∈ l.task.parties := by
    simpa [b.old.new] using ((mem_others_iff (l := { l with party := i }) b.1).1 (Keep.partners_sub (l := { l with party := i }) b.1 m)).2
  have honest {i j} (hj : j ∈ l.task.parties \ G.corrupt) (m : i ∈ l.task.partners j) (u) (hu : u ≠ Use.online) :
      (Finding.named z₁.2.1.1 E j i).1 u = ((o j).streams i).1 u ∧ (Finding.named z₁.2.1.1 E j i).2 u = ((o j).streams i).2 u := by
    obtain ⟨a, ha, n, sm⟩ := runs j hj
    obtain ⟨a', ha', s⟩ := on₁.kept.1 _ a ha
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (sm i m)
    have := (cl.has j hj a' (ef j hj ▸ ha')).1 i m x (by rw [s.1 n]; exact hx) u hu
    rwa [Finding.named, show z₁.2.1.1.1.runs[E j]? = some a from ha, Option.bind_some, hx]
  have all (j) (m : j ∈ l.task.partners i) (u) (hu : u ≠ Use.online) : ((Finding.ownAt z₁.2.1.1 (seen g (sh z₁.2)) l H E i).streams j).1 u = ((o i).streams j).1 u ∧
      ((Finding.ownAt z₁.2.1.1 (seen g (sh z₁.2)) l H E i).streams j).2 u = ((o i).streams j).2 u := by
    simp only [Finding.ownAt]
    split_ifs with c c'
    · obtain ⟨h1, -, h3, h4⟩ := hk i hi j m
      have := corrupt_key ok g₁ t₁ ((on₁.trans on).names.length_le.trans no.1) (mt (collided_on (on₁.trans on)) no.2.1) b first F hz' td' no.1
        (gr₁.trans gr) (on₁.trans on) (mem_inter.2 ⟨hi, c⟩) (mem_inter.2 ⟨old m, c'⟩) m h1 h3 (mt ng no.2.2.2.2)
      rw [h4, this, this]; exact ⟨rfl, rfl⟩
    · have m' := partners_symm b hi m
      have := honest (mem_sdiff.2 ⟨old m, c'⟩) m' u hu
      rw [(hk j (old m) i m').2.2.2] at this; rw [(hk i hi j m).2.2.2, (hk i hi j m).2.1]; exact this.symm
    · exact honest (mem_sdiff.2 ⟨hi, c⟩) m u hu
  exact ⟨fun j _ => ⟨fun m => ⟨fun b => ⟨(all j m (.point b) nofun).1, (all j m (.deal b) nofun).1⟩, (all j m .rounding nofun).1,
      fun f _ => by rw [(all j m (.opening f) nofun).1]⟩, fun m => ⟨fun b => ⟨(all j m (.point b) nofun).2, (all j m (.deal b) nofun).2⟩,
      (all j m .rounding nofun).2, fun f _ => by rw [(all j m (.opening f) nofun).2]⟩⟩, rfl, fun _ _ => rfl⟩
omit F ok b hz' td' gr on no ef in
theorem same_deal (i) : Find.SameDeal l.task { o i with streams := (o₁ i).streams } (o₁ i) := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, own⟩ := pin
  exact ⟨rfl, (own i).2.trans (by rw [cl.hand])⟩
theorem bad_back (h : Find.BadOf l.task (Find.totalsOf l.task o)) : Find.BadOf l.task (Find.totalsOf l.task o₁) := by
  refine Find.badOf_congr (o := fun i => { o i with streams := (o₁ i).streams }) b.old.new (fun j _ => same_deal pin cl j) ?_
  have al (j) (hj : j ∈ l.task.parties \ G.corrupt) := alike F ok b hz' td' gr on no pin cl ef (mem_sdiff.1 hj).1
  convert h using 1
  unfold Find.totalsOf; split_ifs with c
  · funext d n
    exact congrArg (fun v : Vals => (v n).1) (Step.through_congr fun j mj => Sight.points_eq ok.1 b.1 (al j (Find.core_plain b.old.new mj).2) _ _)
  · funext d n
    have e (d) (x : ℕ) : through G.point (Packed.core l.task d) (Packed.pointsOf l.task (fun i => { o i with streams := (o₁ i).streams }) d) x =
        through G.point (Packed.core l.task d) (Packed.pointsOf l.task o d) x := Step.through_congr fun j mj => Sight.pack_points c (al j (Find.core_mem mj).2) d
    simp only [values, e]
theorem share_eq (hi : i ∈ l.task.parties) {n} (lt : n < 2816 * l.task.candidates) : l.task.plan.additiveShare l.task i (o₁ i) n = l.task.plan.additiveShare l.task i (o i) n := by
  have a := alike F ok b hz' td' gr on no pin cl ef hi
  have s := same_deal pin cl i
  have cx : l.task.plan.nonceMask l.task i (o₁ i) n = l.task.plan.nonceMask l.task i { o i with streams := (o₁ i).streams } n := by
    by_cases c : l.task.slots = 0
    · have := s.2; simp only [Task.hands_plain c, if_true] at this
      simp only [Plan.cx_plain c, Plan.points, PartyState.curve, this]
    · have Q := (⟨ok.1, b.1, c⟩ : Packed.Ok l.task).facts
      have hc : 0 < polysPerUnit l.task := by have := Q.c_pos; omega
      have u : polysPerUnit l.task * (n / 256) + n % 256 % polysPerUnit l.task < polysPerUnit l.task * (11 * l.task.candidates) := split_lt (Nat.mod_lt _ hc) (by omega)
      have v : n % 256 / polysPerUnit l.task < l.task.slots := (Nat.div_lt_iff_lt_mul hc).2 (by have := Q.c_k.1; rw [mul_comm]; omega)
      have w := Q.tieAt_lt (n := polysPerUnit l.task * (n / 256) + n % 256 % polysPerUnit l.task) (by linarith) v
      have x := (sizes G _ ⟨ok.1, b.1, c⟩).counts.2.2.1
      simp only [Plan.cx_packed c, nonceMask]
      rw [s.points c i true (by simp only [Packed.count, if_true]; omega), s.points c i true (by simp only [Packed.count, if_true] at x ⊢; omega)]
  rw [Sight.cx_eq ok.1 b.1 a] at cx
  simp only [Plan.additiveShare, Plan.weightedMask, Pi.smul_apply, cx, ← Sight.round_eq ok.1 b.1 a]
omit F ok hz' td' gr on no pin cl ef in
theorem cands_le : l.task.candidates ≤ 64 := by
  have K : l.task.attempts ≤ 32 := by obtain ⟨S, key, K, e⟩ := b.form; have := b.1; rw [e] at this ⊢; exact this.2.2.2.2.1
  unfold Task.candidates Task.audits; split_ifs <;> omega
theorem past_of {θ : Finding.Bound G} {dr : Bytes} {d : Party G → ℕ → Pair} {r : Broadcast G} (nu : l.ditherSalt.length = 64) (e1 : θ.t = l.task) (e2 : List.ofFn θ.rid = l.sid)
    (e3 : θ.src = fun i c => pick fun e => Finding.Low N e ∧ (cellAt g e "seed" (seedAt l H i c)).read 0 192 = (H.octets 0 i).getD c [])
    (e4 : θ.X = fun i c => both (after (2816 * c) (l.task.plan.additiveShare l.task i (o₁ i)))) (e5 : r.audited = (θ.rows g dr).audited) (e6 : r.rows = (θ.rows g dr).rows)
    (hd : ∀ i ∈ l.task.rounders \ G.corrupt, ∃ a ∈ (wd z.2).runs[E i]?, a.own.2 = d i) (au : #r.audited = l.task.audits ∧ r.audited ⊆ range l.task.candidates)
    (h : ∃ n < 40, ¬ Find.RowOk l.task (Find.rowSum l.task r (Find.residues l.task o) n)) : θ.Past g l.ditherSalt dr d := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨n, hn, ?_⟩
  rw [e1]; convert h using 2
  unfold Find.rowSum
  rw [← e5, ← e6]
  refine sum_congr rfl fun m hm => sum_congr rfl fun i hi => ?_
  have lt : m / 2816 < (r.audited.sort (· ≤ ·)).length := by
    have := mem_range.1 (mem_filter.1 hm).1; rw [length_sort, au.1]; omega
  have hc : (r.audited.sort (· ≤ ·)).getD (m / 2816) 0 < l.task.candidates := by
    rw [List.getD_eq_getElem _ _ lt]; exact mem_range.1 (au.2 ((mem_sort _).1 (List.getElem_mem lt)))
  generalize (r.audited.sort (· ≤ ·)).getD (m / 2816) 0 = c at hc
  have ho := Find.mem_old_of_rounder hi
  rw [Find.residues, e4, e3, e2]
  dsimp only
  rw [Find.both_congr (x := after (2816 * c) (l.task.plan.additiveShare l.task i (o₁ i))) (y := after (2816 * c) (l.task.plan.additiveShare l.task i (o i))) fun n u => share_eq F ok b hz' td' gr on no pin cl ef ho (by omega)]
  congr 2
  split_ifs with q
  · obtain ⟨z₁, I, -, -, -, on₁, ⟨r64, f, mf, u⟩, nn, -⟩ := pin
    obtain ⟨x, x1, x2, x3⟩ := cl.seeds i hi c hc
    simp only [Out, not_or, not_lt] at no
    have K := cands_le b
    rw [x3, corrupt_dith ok hz' td' no.1 no.2.1 b ⟨r64, f, (on₁.trans on).firsts.subset mf, u⟩ (mem_inter.2 ⟨ho, q⟩) (nn i (mem_inter.2 ⟨ho, q⟩)) nu
      (by omega) x1 x2]
  · obtain ⟨a, ha, e⟩ := hd i (mem_sdiff.2 ⟨hi, q⟩)
    rw [← e]; exact (cl.has i (mem_sdiff.2 ⟨ho, q⟩) a (ef i (mem_sdiff.2 ⟨ho, q⟩) ▸ ha)).2.2 le_rfl c hc hi
omit F ok b hz' td' gr on no pin cl ef
theorem word_eq {M word ps n} (m : Field.word n ∈ l.fields) : (⟨csOf' l M word, ps⟩ : Cut G).word = word := by
  unfold Cut.word Cut.find
  rcases e : List.findSome? _ (csOf' l M word) with _ | y
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m
    have := List.findSome?_eq_none_iff.1 e ((.word n, none), word) (List.mem_map.2 ⟨((.word n, none, [], n), word),
      List.mem_flatMap.2 ⟨_, List.mk_mem_zipIdx_iff_getElem?.2 hk, List.mem_singleton_self _⟩, rfl⟩)
    cases this
  · obtain ⟨x, mx, u⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨z, v, rfl⟩ := List.mem_map.1 mx
    obtain ⟨⟨f, k⟩, -, v⟩ := List.mem_flatMap.1 v
    cases f <;> simp only [csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at v
    all_goals first | (subst v; cases u; done) | (obtain ⟨_, _, rfl⟩ := v; cases u; done) | (subst v; cases u; rfl)
end MoulinHelped.ByteBlame.Road.Empty
