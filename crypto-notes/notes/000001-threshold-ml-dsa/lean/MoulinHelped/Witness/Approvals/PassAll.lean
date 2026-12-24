import MoulinHelped.Proof.Approvals.CoreAll
import MoulinHelped.Proof.Approvals.GateEnds
import MoulinHelped.Proof.Approvals.WireAll
import MoulinHelped.Witness.Approvals.PassMore
import MoulinHelped.Witness.Approvals.Spec
noncomputable section
namespace MoulinHelped.Approvals.Wit.Pass
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' : Hosts G} {z z' : St G} {β : Type}

theorem reached_more (ok : k.Ok) : ∃ I : St G → Prop, (∀ z, I z → WireFacts o h z) ∧
    (∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z') ∧
    ∀ z, Reach k o h z → I z.2 ∧ (¬ Clash h z.1.seen → Good k o h z.1 z.2 ∧ More z.1 z.2) := by
  obtain ⟨I, h0, hI, hs⟩ := wired cored G k o h ok
  refine ⟨I, hI, hs, fun z r => ?_⟩
  induction r with
  | first pk => exact ⟨h0 pk, fun _ => ⟨good_first pk, by simp, by simp, by simp, by simp, by simp⟩⟩
  | @step x z y z' _ t ih =>
    obtain ⟨i, g⟩ := ih
    suffices (I z'.2 ∧ Keeps k o h z.1 z.2 z'.1 z'.2) ∧ (Good k o h z.1 z.2 → More z.1 z.2 → Good k o h z'.1 z'.2 → More z'.1 z'.2) from
      ⟨this.1.1, fun n => let u := g fun u => n (u.mono this.1.2.1); ⟨this.1.2.2 n u.1, this.2 u.1 u.2 (this.1.2.2 n u.1)⟩⟩
    have pass {x : ByteMove G} {y : x.Reply} (t : Path (Makes k o h) ((·, z.1) <$> call x) z.2 (y, z'.1) z'.2)
        (c : Makes k o h x z.2 y z'.2 → Wrote o h x z.2 y z'.2 → Calm z.2 z'.2 ∧ z'.2.1.links = z.2.1.links ∧ z'.2.1.stored = z.2.1.stored) :
        (I z'.2 ∧ Keeps k o h z.1 z.2 z'.1 z'.2) ∧ (Good k o h z.1 z.2 → More z.1 z.2 → Good k o h z'.1 z'.2 → More z'.1 z'.2) := by
      obtain ⟨y', z₁, m, e, rfl⟩ := t
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      obtain ⟨i', w⟩ := hs _ _ _ _ i m
      obtain ⟨c₁, c₂, c₃⟩ := c m w
      rw [e']
      exact ⟨⟨i', fun _ => id, fun _ g => g.calm c₁ (g.tied_same grows_refl rfl c₂ c₁.2)⟩,
        fun _ m _ => m.keep rfl c₃ (fun _ => .inl) m.traces (c₂ ▸ m.dg)⟩
    rcases x with w | x
    · obtain ⟨e, u⟩ := word_keeps w _ _ _ t
      have := word_more w _ _ _ t
      rw [e]; exact ⟨⟨i, u⟩, fun _ m _ => this m⟩
    cases x with
    | committee => exact ⟨roster_keeps hs i _ _ _ _ _ t, fun _ m _ => roster_more hs i m _ _ _ _ _ t⟩
    | start => exact ⟨start_keeps hI hs i _ _ _ _ _ t, fun g m _ => start_more hs i g m _ _ _ _ _ t⟩
    | reply => exact ⟨reply_keeps hI hs i _ _ _ _ _ _ t, fun g m => reply_more hI hs i g m _ _ _ _ _ _ t⟩
    | abort => exact ⟨stop_keeps hs i _ _ _ _ t, fun _ m _ => stop_more hs i m _ _ _ _ t⟩
    | sign => exact ⟨wave_keeps hI hs i _ _ _ _ _ t, fun g m _ => wave_more hI hs i g m _ _ _ _ _ t⟩
    | ora => exact pass t fun _ w => by rw [w.2]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | fn => exact pass t fun _ w => by rw [w.1]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | outside => exact pass t fun m w => ⟨w.1, w.2, same_outside (k := k) _ _ _ _ _ _ _ _ _ _ m⟩
    | hedge => exact pass t fun m w => ⟨w.1, w.2, same_hedge (k := k) _ _ _ _ _ m⟩
    | refused => exact pass t fun m w => ⟨w.1, w.2, same_refused (k := k) _ _ _ _ _ m⟩
theorem disk_reads (g : Good k o h d z) (w : WireFacts o h z) (m : More d z) {e} (me : e ∈ d.disk) : e.2.Reads := by
  obtain ⟨data, u⟩ := g.home.1 (g.filed e me).home
  exact ⟨(congrArg List.length (w.rosters.1 _ u).1).trans (hashOf_length ..), disk_name g me, m.old e me⟩
theorem read_disk (g : Good k o h d z) {e} (me : e ∈ d.disk) : d.read k (k.host e.1) e.2.committee = some e := by
  rcases u : d.read k (k.host e.1) e.2.committee with _ | e'
  · exact (read_none u e me ⟨rfl, rfl⟩).elim
  · obtain ⟨a, b, c⟩ := read_some u; rw [g.one a me b c]
theorem can {p : D G β} {Φ : Option β → Hosts G → St G → Prop} (u : ¬ Wp k o h p d z fun r d' z' => ¬ Φ r d' z') :
    ∃ r d' z', Path (Makes k o h) (p d) z (r, d') z' ∧ Φ r d' z' :=
  by_contra fun n => u fun r d' z' t v => n ⟨r, d', z', t, v⟩
theorem can_word {w : OperatorCall G} {Φ : Hosts G → Prop} (u : ¬ Wp k o h (w.answer k) d z fun r d' z' => ¬ (r = some () ∧ z' = z ∧ Φ d')) :
    ∃ d', Grants k o h d z w d' ∧ Φ d' := by
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can u; exact ⟨d', t, v⟩
theorem own_iff {hh r e} {P : Option (Party G × Report) → Hosts G → St G → Prop} (u : d.read k hh r.committee = some e) (a : e.2 = r) (b : r.Reads) :
    Wp k o h (ownRecord k hh r) d z P ↔ P (some e) (d.saw [keyIn o h r, imageIn o r, keyIn o h r, imageIn o r]) z := by
  simp only [ownRecord, wp_bind, wp_get, u, wp_keyHash, wp_need, wp_pure, saw_saw, a, b, true_and, true_implies, not_true,
    false_implies, and_true]; rfl
theorem certifies {f} (u : Certifies k o h d z f) : Takes' o h f := by
  obtain ⟨d', t⟩ := u
  exact of_decide_eq_true (Option.some.inj ((wp_certified (P := fun r _ _ => r = some (decide (Takes' o h f))) f).2 rfl _ _ _ t)).symm
theorem can_start {j data v kind K roster seats name more r new joins gr} (e : decodeParts data = some (v :: [kind] :: K :: roster :: seats :: name :: more))
    (en : (if kind = 3 then more.headD [] else roster) = new) (ej : decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, new) ∈ d.committees) = joins)
    (eg : (if kind = 2 ∨ kind = 4 then none else d.grants.find? fun g => g.host = k.host j ∧ g.joins = joins ∧ g.r.name = name ∧ g.new = new) = gr)
    (h1 : (kind = 2 ∨ kind = 4) ∨ ∃ x ∈ gr, x.apart) (h2 : (if joins then gr.map (·.r) else ((d.read k (k.host j) roster).filter (·.1 = j)).map (·.2)) = some r)
    (h3 : kind ≠ 1 → r.committee = roster ∧ r.name = name ∧ more.getLast? = some (keyOf o h r.rho r.t)) {y z'}
    (mk : Makes k o h (.start j data) z (some y) z') :
    ∃ d', Takes k o h (.inr (.start j data)) (d, z) (some y) (d', z') ∧ ∃ τ ∈ d'.traces[d.traces.length]?, τ.live := by
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (k := k) (o := o) (h := h) (d := d) (z := z) (p := act k (.start j data))
    (Φ := fun r d' z₁ => r = some y ∧ z₁ = z' ∧ ∃ τ ∈ d'.traces[d.traces.length]?, τ.live) fun W => by
      simp only [act, starting, wp_bind, wp_get, e, en, ej, eg, wp_need, h2] at W
      have W := W.1 h1
      simp only [wp_ite, wp_bind, wp_keyHash, wp_need, wp_pass, wp_modify, wp_pure, id] at W
      by_cases k1 : kind ≠ 1
      · exact (W.1 k1).1 (h3 k1) _ _ mk ⟨rfl, rfl, by simp [Hosts.saw]⟩
      · exact W.2 k1 _ _ mk ⟨rfl, rfl, by simp⟩
  exact ⟨d', t, v⟩
variable {I : St G → Prop} (hI : ∀ z, I z → WireFacts o h z) (hs : ∀ x z y z', I z → Makes k o h x z y z' → I z' ∧ Wrote o h x z y z')
  (i : I z)
include hI hs i
theorem taken {j parts y z'} (mk : Makes k o h (.start j (encode parts)) z (some y) z') : decodeParts (encode parts) = some parts ∧
    ∃ l, z'.1.links = z.1.links ++ [l] ∧ l.party = j ∧ l.parts = parts ∧ Reads o h z' l ∧ ∀ y ρ, Home z'.1 y ρ → Home z.1 y ρ := by
  obtain ⟨i', c, ⟨u, -⟩ | ⟨-, l, hl, e1, e2, -⟩⟩ := hs _ _ _ _ i mk
  · cases u
  have rd := (hI z' i').links l (by simp [hl])
  have e : l.parts = parts := by
    refine encode_inj _ _ ?_ (decode_sound _ _ e2)
    have len : l.parts.length ≤ 9 := by
      obtain ⟨-, -, -, _, _, _, _, _, r⟩ := rd
      revert r; cases l.task
      exacts [fun r => by simp [r.1], fun ⟨_, r, _⟩ => by rcases r with u | ⟨_, u⟩ <;> simp [u], fun ⟨_, r, _⟩ => by simp [r]]
    have (p : List Bytes) (s : Short p) : (encode p).length ≤ p.length * (2 ^ 100 + 257) := by
      induction p with
      | nil => simp [encode_nil]
      | cons a p ih =>
        have a1 := s a List.mem_cons_self; have a2 := ih fun _ m => s _ (List.mem_cons_of_mem _ m)
        have a3 := lenBytes_lt (a1.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num) : 2 ^ 100 < 2 ^ 2037))
        rw [encode_cons]; simp only [List.length_append, List.length_cons, List.length_reverse, le_length, Nat.add_mul]; omega
    refine (this _ rd.2.2.1).trans_lt ((Nat.mul_le_mul_right _ len).trans_lt ?_)
    exact (show 9 * (2 ^ 100 + 257) < 2 ^ 104 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  exact ⟨e ▸ e2, l, hl, e1, e, rd, fun y ρ u => by simpa only [Home, c.1] using u⟩
theorem pass_batch (g : Good k o h d z) (m : More d z) (j v K r s n T x) : Starts k o h d z j (encode [v, [2], K, r, s, n, T, x]) := fun y z' mk => by
  obtain ⟨e, l, hl, e1, e2, ⟨ok, hj, -, _, _, _, _, _, rd⟩, hm⟩ := taken hI hs i mk
  obtain ⟨l', hl', u⟩ := (begun_start (k := k) j _ _ _ _ mk).2 rfl
  obtain rfl : l' = l := by simpa [hl] using hl'.symm
  rw [e2] at rd u
  generalize l'.task = t at ok hj rd u
  cases t with
  | keygen => simp at rd
  | reshare => simp at rd
  | batch S key K' =>
    obtain ⟨T', rd, ho, -⟩ := rd
    simp only [List.cons.injEq, and_true] at rd
    obtain rd | ⟨_, -, c, -⟩ := rd
    swap; · exact absurd c (by decide)
    obtain ⟨-, -, -, rfl, -, rfl, -, rfl⟩ := rd
    have js : j ∈ S := by simpa [honest, Task.parties, Task.receivers, e1] using (Finset.mem_sdiff.1 hj).1
    obtain ⟨w, mw, w1, w2, rfl⟩ := u S key K' rfl
    obtain ⟨R, mR, r1, r2, r3⟩ := m.recs w mw
    rw [w1 js] at mR
    have hh : G.committee j = w.2.2.1.committee := mem_on.1 (ok.1 js)
    have ro : R.committee = r := g.hash_of (hI z i) (g.filed _ mR).home (hh ▸ g.home.2 (hm _ _ ho))
    exact can_start (r := R) e rfl rfl rfl (.inl (.inl rfl)) (by simp [← ro, read_disk g mR]) (fun _ => ⟨ro, r1.trans w2, by rw [r2, r3]; rfl⟩) mk
theorem pass_packed (g : Good k o h d z) (m : More d z) (j v K r s n T x q) : Starts k o h d z j (encode [v, [4], K, r, s, n, T, q, x]) := fun y z' mk => by
  obtain ⟨e, l, hl, e1, e2, ⟨ok, hj, -, _, _, _, _, _, rd⟩, hm⟩ := taken hI hs i mk
  obtain ⟨l', hl', u⟩ := (begun_start (k := k) j _ _ _ _ mk).2 rfl
  obtain rfl : l' = l := by simpa [hl] using hl'.symm
  rw [e2] at rd u
  generalize l'.task = t at ok hj rd u
  cases t with
  | keygen => simp at rd
  | reshare => simp at rd
  | batch S key K' =>
    obtain ⟨T', rd, ho, -⟩ := rd
    simp only [List.cons.injEq, and_true] at rd
    obtain ⟨-, c, -⟩ | ⟨_, rd⟩ := rd
    · exact absurd c (by decide)
    obtain ⟨-, -, -, rfl, -, rfl, -, -, rfl⟩ := rd
    have js : j ∈ S := by simpa [honest, Task.parties, Task.receivers, e1] using (Finset.mem_sdiff.1 hj).1
    obtain ⟨w, mw, w1, w2, rfl⟩ := u S key K' rfl
    obtain ⟨R, mR, r1, r2, r3⟩ := m.recs w mw
    rw [w1 js] at mR
    have hh : G.committee j = w.2.2.1.committee := mem_on.1 (ok.1 js)
    have ro : R.committee = r := g.hash_of (hI z i) (g.filed _ mR).home (hh ▸ g.home.2 (hm _ _ ho))
    exact can_start (r := R) e rfl rfl rfl (.inl (.inr rfl)) (by simp [← ro, read_disk g mR]) (fun _ => ⟨ro, r1.trans w2, by rw [r2, r3]; rfl⟩) mk
theorem pass_key (g : Good k o h d z) (j roster v K s) (free : d.read k (k.host j) (hashOf h "cohort" [roster]) = none) :
    ∃ d', Grants k o h d z (.key (k.host j) roster) d' ∧ Starts k o h d' z j (encode [v, [1], K, hashOf h "cohort" [roster], s, []]) := by
  refine can_word fun W => ?_
  simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_get, wp_need, wp_modify] at W
  refine W.1 free ⟨trivial, trivial, fun y z' mk => ?_⟩
  obtain ⟨e, l, hl, e1, e2, ⟨ok, hj, -, _, _, _, _, _, rd⟩, hm⟩ := taken hI hs i mk
  rw [e2] at rd
  generalize l.task = t at ok hj rd
  cases t with
  | batch => simp at rd
  | reshare => simp at rd
  | keygen ρ =>
    simp only [List.cons.injEq, and_true] at rd
    obtain ⟨⟨-, -, -, rfl, -⟩, ho⟩ := rd
    have hh : G.committee j = ρ := by simpa [honest, Task.parties, Task.receivers, e1, mem_on] using (Finset.mem_sdiff.1 hj).1
    have := g.home.2 (hm _ _ ho)
    exact can_start (joins := true) e rfl (by simpa [Hosts.saw, hh] using this) (by rw [if_neg (by decide)]; exact List.find?_cons_of_pos (by simp))
      (.inr ⟨_, rfl, trivial⟩) rfl (fun u => (u rfl).elim) mk
theorem pass_hand (g : Good k o h d z) (j) (joins : Bool) (f : File) (old new v K s) (c : Takes' o h f) (a1 : f.1.committee = hashOf h "cohort" [old])
    (a2 : titleOf old = titleOf new) (a3 : labelOf old ≠ labelOf new) (a4 : joins = true ↔ (G.committee j, hashOf h "cohort" [new]) ∈ d.committees)
    (a5 : ∀ g ∈ d.grants, g.new ≠ hashOf h "cohort" [new])
    (a6 : if joins then d.read k (k.host j) (hashOf h "cohort" [new]) = none else (j, f.1) ∈ d.disk) :
    ∃ d', Grants k o h d z (.reshare (k.host j) joins f old new 1) d' ∧
      Starts k o h d' z j (encode [v, [3], K, f.1.committee, s, f.1.name, hashOf h "cohort" [new], keyOf o h f.1.rho f.1.t]) := by
  have fin (l) : Starts k o h { d.saw l with grants := .replicate 1 ⟨k.host j, joins, f.1, hashOf h "cohort" [new], labelOf old ≠ labelOf new⟩ ++
      (d.saw l).grants } z j (encode [v, [3], K, f.1.committee, s, f.1.name, hashOf h "cohort" [new], keyOf o h f.1.rho f.1.t]) := fun y z' mk =>
    can_start (joins := joins) (r := f.1) (taken hI hs i mk).1 rfl (by cases joins <;> simpa [Hosts.saw] using a4)
      (by rw [if_neg (by decide)]; exact List.find?_cons_of_pos (by simp)) (.inr ⟨_, rfl, a3⟩)
      (by
        cases joins
        · show ((d.read k (k.host j) f.1.committee).filter (·.1 = j)).map (·.2) = _
          rw [show d.read k (k.host j) f.1.committee = some (j, f.1) from read_disk g a6]; simp [Option.filter]
        · rfl) (fun _ => ⟨rfl, rfl, rfl⟩) mk
  refine can_word fun W => ?_
  simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_certified, wp_need, saw_saw] at W
  have W := W.1 ⟨decide_eq_true c, a1, a2⟩
  cases joins
  · simp only [Bool.false_eq_true, if_false, wp_bind, wp_map, wp_modify] at W
    rw [own_iff (d := Hosts.saw d _) (hh := k.host j) (r := f.1) (e := (j, f.1)) (read_disk g a6) rfl c.1] at W
    simp only [saw_saw] at W
    exact W ⟨trivial, trivial, fin _⟩
  · simp only [if_true, wp_bind, wp_get, wp_need] at W
    have W := W.1 a6
    rw [List.find?_eq_none.2 fun x (m : x ∈ (Hosts.saw d _).grants) u => a5 x m (of_decide_eq_true u).2.2.2] at W
    simp only [wp_bind, wp_pure, wp_modify] at W
    exact W ⟨trivial, trivial, fin _⟩
omit hI in
theorem pass_wave (g : Good k o h d z) (m : More d z) {c a b m' x y z' τ} (e : d.traces[c]? = some τ) (lv : τ.live)
    (ap : (k.host τ.party, τ.parts.getD 5 [], m') ∈ d.approved) (sh : (encode [a, b, m', x]).length < 2 ^ 100)
    (mk : Makes k o h (.sign c (encode [a, b, m', x])) z (some y) z') :
    ∃ d', Takes k o h (.inr (.sign c (encode [a, b, m', x]))) (d, z) (some y) (d', z') := by
  obtain ⟨-, -, -, -, ⟨u, -⟩ | ⟨-, l, -, -, -, -, -, hl, -, -, bt, -⟩⟩ := hs _ _ _ _ i mk
  · cases u
  have sp := (g.traces.2 c τ l e hl).spent
  have sp : ¬ τ.makes ∧ ¬ τ.joins := by revert bt sp; cases l.task <;> simp [Spent]
  obtain ⟨_, d', _, t, rfl, rfl⟩ := can (k := k) (o := o) (h := h) (d := d) (z := z) (p := act k (.sign c (encode [a, b, m', x])))
    (Φ := fun r _ z₁ => r = some y ∧ z₁ = z') fun W => by
      simp only [act, wp_bind, wp_get, e, decode_encode _ (sh.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))), wp_need, wp_ite,
        wp_set, wp_pass, wp_modify, wp_pure, id] at W
      have W := W.1 ⟨lv, sp.2, fun _ => (m.traces τ (List.mem_of_getElem? e)).2 sp.1 ▸ ap⟩
      by_cases kp : (.ofNat 256 (G.point τ.party) : Fin 256) ∈ (τ.parts.getD 6 []).tail
      · exact W.1 kp _ _ mk ⟨rfl, rfl⟩
      · exact W.2 kp _ _ mk ⟨rfl, rfl⟩
  exact ⟨d', t⟩
end MoulinHelped.Approvals.Wit.Pass
namespace MoulinHelped.Approvals.Wit
open Classical Shared.Games MoulinHelped.Approvals.Wit.Pass
theorem mirrors : Mirrors := fun G k o h d z ⟨ok, r, n⟩ x mx => by
  obtain ⟨I, hI, -, u⟩ := reached_more (o := o) (h := h) ok
  obtain ⟨i, v⟩ := u _ r; obtain ⟨g, m⟩ := v n
  obtain ⟨R, a, b⟩ := m.recs x mx
  exact ⟨R, a, disk_reads g (hI _ i) m a, b⟩
theorem passes : Passes := fun G k o h d z ⟨ok, r, n⟩ => by
  obtain ⟨I, hI, hs, u⟩ := reached_more (o := o) (h := h) ok
  obtain ⟨i, v⟩ := u _ r; obtain ⟨g, m⟩ := v n
  refine ⟨fun j v K r s n T x => ⟨pass_batch hI hs i g m j v K r s n T x, pass_packed hI hs i g m j v K r s n T x⟩, pass_key hI hs i g, fun j joins f old new v K s x c a1 a2 a3 e a4 a5 a6 =>
    e ▸ pass_hand hI hs i g j joins f old new v K s (certifies c) a1 a2 a3 a4 a5 a6, fun c a b y z' τ e lv free mk => ?_,
    fun e me => ⟨can_word fun W => ?_, fun σ m' c nm => can_word fun W => ?_⟩, fun c a b m' x y z' τ e => pass_wave hs i g m e⟩
  · obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (k := k) (o := o) (h := h) (d := d) (z := z) (p := act k (.reply c a b))
      (Φ := fun r d' z₁ => r = y ∧ z₁ = z' ∧ ∃ τ' ∈ d'.traces[c]?, τ'.live) fun W =>
        (respond_iff e lv fun u => free u.1).1 W y z' mk ⟨rfl, rfl, τ.next h a b, by
          simp only [Held.replied]; split_ifs <;> exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, lv⟩
    exact ⟨d', t, v⟩
  · simp only [OperatorCall.answer, wp_bind] at W
    rw [own_iff (read_disk g me) rfl (disk_reads g (hI _ i) m me)] at W
    simp only [wp_holding, wp_modify] at W
    exact W ⟨trivial, trivial, List.mem_cons_self⟩
  · simp only [OperatorCall.answer, wp_bind, wp_certified, wp_need] at W
    have W := W.1 ⟨nm, decide_eq_true (certifies c)⟩
    rw [own_iff (d := Hosts.saw d _) (e := e) (read_disk g me) rfl (disk_reads g (hI _ i) m me)] at W
    simp only [wp_modify] at W
    exact W ⟨trivial, trivial, List.mem_cons_self⟩
end MoulinHelped.Approvals.Wit
