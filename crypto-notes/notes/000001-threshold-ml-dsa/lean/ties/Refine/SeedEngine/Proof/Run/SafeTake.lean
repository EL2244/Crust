import Refine.SeedEngine.Proof.Run.SafeGood
/-! # take finds what it reads, and keeps the invariant -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {x : Party} {aes : Cipher} {k : keys.Keys}

theorem me_lt (h : Core x) : x.me < x.plan.terms.n.val := h.1.plain.target_lt h.2.2.1
/-- After an inner step of take. -/
def Took (a : Move Unit) : Prop := Core a.2 ∧ ∀ u, a.1 = .ok u → At a.2 a.2.done

theorem drawn_mems {P : Plan} {m : Mem} (R : Framed P) (F : FlowOk P) (hj : k.me.val < P.terms.n.val) (b : Bits P m) (hs : m.stars = []) (rid) :
    Mems P k.me.val (drawn aes P k .Mask rid (drawn aes P k .Source rid m)) 0 0 0 0 := by
  have due {w} (f : Free P w) (h : Due P 0 0 w) : DrawnFrom P w .Source ∨ DrawnFrom P w .Mask := by
    rcases h with h | h | ⟨G, a, h⟩
    · omega
    · obtain ⟨p, hp', o, ho, rfl, -⟩ := shown_gained F f.1 h.1
      have := (gained_facts R hp' ho).2
      have := (R.steps p hp').2.2.2.1
      have := h.2
      simp_all
    · exact f.2.2 G a h
  refine ⟨fun _ w f du _ => ?_, fun w f du kn => ?_, fun p hp a ha _ c => ?_, fun p hp t => ?_, drawn_bits _ _ _ _ (drawn_bits _ _ _ _ b),
    fun a (ha : a ∈ m.stars) => by simp [hs] at ha, show m.stars.length ≤ _ by simp [hs], fun p hp a ha _ =>
      (also_facts R hp ha).2.2.1.2.1 ▸ drawn_point aes k rid (F.also.2 _ (step_mem hp) a ha)⟩
  · rcases due f du with h | h
    · exact (drawn_more ..).points w (drawn_point aes k rid h).there
    · exact (drawn_point aes k rid h).there
  · rcases due f du with h | h
    · exact (drawn_more ..).values w (drawn_value R F aes rid h f.1 hj kn)
    · exact drawn_value R F aes rid h f.1 hj kn
  · have w := (mask_kind R hp ha).1
    have d := (F.masks p hp a ha).1.resolve_right fun ⟨⟨b, e⟩, _⟩ => not_drawn (by rw [e]; trivial) (c.resolve_right (by omega))
    exact ⟨w.2.1 ▸ drawn_point aes k rid d, drawn_value R F aes rid d w.1 hj⟩
  · have := (R.steps p hp).2.2.2.1; omega
theorem first_waits {P : Plan} {me : ℕ} {m : Mem} : Waits P me m ((List.range (rounds P + 1)).map (waitsAt P)) 0 := by
  refine ⟨by simp, fun l hl w hw => ?_, fun w hw lo _ t => .inl ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hl
    simp only [waitsAt, List.mem_filter, List.mem_range, decide_eq_true_eq] at hw
    exact ⟨hw.1, hw.2.2⟩
  · rw [bang (by simp; omega)]
    simp [waitsAt, hw, lo]

theorem joined_fine (G : Good x) (s : x.stage = .Joined) (hk : x.On k) (reply : Bytes) : Fine (x.joined aes k reply) Took := by
  obtain ⟨C, G⟩ := G
  rw [s] at G
  obtain ⟨d, wa, li, cl, b, kn, st⟩ := G
  obtain ⟨R, F, -⟩ := id C
  have hj : k.me.val < x.plan.terms.n.val := hk.1 ▸ me_lt C
  have M := drawn_mems (aes := aes) R.plain.toFramed F hj b st x.rid
  have K := drawn_known F aes .Mask x.rid hj (drawn_known F aes .Source x.rid hj (hk.1 ▸ kn))
  rw [hk.1] at M K
  have ch : Checks x.plan x.me x.claims.length x.coins.isSome 0 0 := ⟨by simp [cl], fun _ t => by omega, fun t => by omega⟩
  unfold Party.joined
  split
  · exact .pure ⟨C, by simp⟩
  split
  · exact .pure ⟨C, by simp⟩
  dsimp only
  split
  · rename_i some
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 some
    refine .need (fun D hD e w hw => ?_) (.pure ⟨C, fun _ _ => ?_⟩)
    · obtain ⟨a, b⟩ := ((F.link l hl).2.2.2.2 D hD).1 w hw
      exact M.values _ (free_of a) (.inr (.inr (source_drawn b))) (e ▸ dealer_knows F hD _ (by simp [hw]))
    · have g := grows_linkStart (σ := 0) (m := drawn aes x.plan k .Mask x.rid (drawn aes x.plan k .Source x.rid x.mem)) (me := x.me) F
      simp only [At, d, wa]
      refine ⟨M.grows R.plain g, first_waits, g.known K, ⟨by simp [some], ?_, ?_, ?_, ?_, ?_⟩, ch⟩
      · rintro y ⟨⟩ _ _ _; rfl
      · intro _ _ _ _ t; omega
      · rintro y ⟨⟩ _ _ _; rfl
      · intro _ _ _ _ _ t; omega
      · intro _ _ _ _ _ t; omega
  · rename_i none
    refine .pure ⟨C, fun _ _ => ?_⟩
    simp only [At, d, wa, li]
    exact ⟨M, first_waits, K, ⟨by simpa using none, by simp, by simp, by simp, by simp, by simp⟩, ch⟩

theorem weigh_fine {d : ℕ} (C : Core x) (e : x.done = d + 1) {c e' s} (M : Mems x.plan x.me x.mem (d + 1) c e' s)
    (L : Links x.plan x.me x.link d (d + 1)) : Fine x.weigh fun o => Links x.plan x.me o (d + 1) (d + 1) := by
  have one {l l' : Link} (a : l ∈ x.plan.link) (b : l' ∈ x.plan.link) : l' = l := Option.mem_unique b a
  unfold Party.weigh
  split
  · rename_i y hy
    split
    · rename_i t
      obtain ⟨l, hl, t⟩ := t
      have c0 := L.before y hy l hl (by omega)
      refine .need ⟨L.early y hy l hl (by omega), c0, M.weigh C.1 C.2.1 hl (by omega)⟩ (.map (.draws fun y' h => ?_))
      obtain ⟨a, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨by simpa [hy] using L.there, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ l' h t; obtain rfl := one hl h; omega
      · rintro _ ⟨⟩ _ _ _; simp [weightsIn]
      · rintro _ ⟨⟩ _ _ _; exact c0
      · intro _ _ _ l' h t; obtain rfl := one hl h; omega
      · intro _ _ _ l' h t; obtain rfl := one hl h; omega
    · rename_i t
      have ne (l) (hl : l ∈ x.plan.link) : d ≠ l.after.val := fun c => t ⟨l, hl, by omega⟩
      exact .pure ⟨L.there, fun y h l hl t => L.early y h l hl (by omega), fun y h l hl t => L.weights y h l hl (by have := ne l hl; omega),
        L.before, L.coin, L.complete⟩
  · rename_i hy
    exact .pure ⟨hy ▸ L.there, by simp, by simp, by simp, by simp, by simp⟩

theorem foldlM_length {α β γ δ : Type} (f : α × List β × γ → δ → Option (α × List β × γ))
    (hf : ∀ a c b, f a c = some b → b.2.1.length = a.2.1.length + 1) (l : List δ) (a b) (h : l.foldlM f a = some b) :
    b.2.1.length = a.2.1.length + l.length := by
  induction l generalizing a with
  | nil => cases h; rfl
  | cons c l ih =>
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [ih a' h2, hf a c a' h1, List.length_cons]; omega
theorem fold_fine (W : Words64) {d : ℕ} (C : Core x) (e : x.done = d + 1) (M : Mems x.plan x.me x.mem (d + 1) (d + 1) (d + 1) (d + 1))
    {b} (K : Checks x.plan x.me x.claims.length b d (d + 1)) (t : Tape) : Fine (x.fold t) fun a => a.2.1.length = x.claims.length := by
  have big : d + 1 ≤ Usize.max := by have := rounds_lt W C.1.plain; have := C.2.2.2; omega
  unfold Party.fold
  refine .need (fun ne => ?_) (.draws fun a h => ?_)
  · obtain ⟨p, w⟩ := K.some (by simpa using ne)
    exact ⟨e ▸ w, fun f hf hl => ⟨M.groups C.1 C.2.1 p hf w (by omega) big, M.kept C.1 p hf hl (by omega) big⟩⟩
  · rw [foldlM_length _ _ _ _ _ h]
    · by_cases n : x.claims.length = 0
      · simp [n]
      · simp [K.all (K.some n).1 (K.some n).2]
    · intro a c b h
      split at h
      · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp
      · cases h; simp

theorem taken_fine (W : Words64) (G : Good x) (s : x.stage = .Sent) (reply : Bytes) : Fine (x.taken reply) Took := by
  obtain ⟨C, G⟩ := G
  rw [s] at G
  obtain ⟨d, M, wa, kn, L, K⟩ := G
  obtain ⟨R, F, me, -⟩ := id C
  unfold Party.taken
  dsimp only
  split
  · exact .pure ⟨C, by simp⟩
  split
  · exact .pure ⟨C, by simp⟩
  rename_i ok
  replace ok : ∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome :=
    fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, hi, c⟩
  have mem {p : ℕ} := R.plain.mem_places (r := x.done + 1) (by omega) d (p := p)
  have r := read_all (m := x.mem) R.plain F (places x.plan (x.done + 1)) (fun p h => (mem.1 h).1)
    ((R.plain.places_sorted (by omega) d).imp Nat.ne_of_lt) (x.openedAt reply) (fun i _ => ⟨_, _, rfl⟩)
    (fun p h a ha => (List.mem_append.1 ha).elim (fun ha => have ha : a ∈ (step x.plan p).mask := by simpa using ha
      (M.masks p (mem.1 h).1 a ha (by rw [(mem.1 h).2]; omega)
        ((F.masks p (mem.1 h).1 a ha).1.imp source_drawn fun t => (mem.1 h).2 ▸ t.2)).1) fun ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
          exact M.also p (mem.1 h).1 b hb (by rw [(mem.1 h).2]; omega)) _ le_rfl ok
  rw [List.take_length] at r
  have e : x.afterReply reply = (List.range (places x.plan (x.done + 1)).length).foldl (init := x.mem) fun m i =>
      Party.shows x.plan (places x.plan (x.done + 1))[i]! ((x.openedAt reply i).getD default) m := by
    rw [Party.afterReply, List.takeWhile_eq_self_iff.2 fun i hi => ok i (List.mem_range.1 hi)]
  rw [← e] at r
  have M' := M.read R.plain F d le_rfl r
  generalize oracle _ _ = t
  let y : Party := { x with mem := x.afterReply reply, g := Refine.Mldsa.read t 0 64, done := x.done + 1 }
  have C' : Core y := ⟨R, F, me, d⟩
  refine (weigh_fine (x := y) C' rfl M' L).bind fun o L' => (fold_fine (x := y) W C' rfl M' K t).bind fun a ha => .pure ⟨C', fun _ _ => ?_⟩
  exact ⟨M', wa.read F r fun p h => (mem.1 h).2.le, fun w hw t => kn w hw (r.back w t), L', ha ▸ K.some, ha ▸ K.all, fun _ => rfl⟩

theorem take_fine (W : Words64) (G : Good x) (reply : Bytes) : Fine (x.take aes k reply) fun a => Good a.2 := by
  have fin {a : Halts (Move Unit)} (h : Fine a Took) :
      Fine ((fun a : Move Unit => Party.ends (a.1, { a.2 with stage := .Ready })) <$> a) fun a => Good a.2 :=
    .map (h.mono fun a t => good_ends t.1 fun u e => ⟨t.1, t.2 u e⟩)
  unfold Party.take
  split
  · rename_i c; exact fin (joined_fine G c.2 c.1 reply)
  split
  · rename_i c
    refine fin ?_
    unfold Party.takenTagged
    split
    exacts [.pure ⟨G.1, by simp⟩, taken_fine W G c.2 _]
  · exact fin (.pure ⟨G.1, by simp⟩)

end Refine.SeedEngine.Batch.Proof.Safe
