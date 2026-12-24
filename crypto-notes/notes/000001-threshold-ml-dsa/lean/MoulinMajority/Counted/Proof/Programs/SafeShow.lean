import MoulinMajority.Counted.Proof.Programs.SafeArc
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Safe
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} {E : Library} {v : Val} {c c' : Code} {m m' β : ℕ} {l : Link G} (k : Kit G)

theorem dither_made : Made (2 ^ 12) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) (i : ℕ) a u, link β l a → sized 8 i u →
    Ev E (pair a u) (l.dither i) (sized (2 ^ 12)) c (2 ^ 20 + 2 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l i a u ha hu => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has (sized 8) i u := ⟨hu⟩
    exact Ev.le (evLe (evCons (a := 514) Ev.want (evCons (a := 514) Ev.want (evCons Ev.wantCode (evCons Ev.wantCode evNil)))))
      (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem evDither {π i : ℕ} [Lends E G k β π] (h : Ev E v l (link β) c m) (h' : Ev E v i (sized 8) c' m') :
    Ev E v (l.dither i) (sized (2 ^ 12)) (.comp (dither_made k).code (.pair c c')) (m + m' + 1 + (2 ^ 20 + 2 * π) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, p, p'⟩ => e ▸ (dither_made k).spec E β π l i u w p p'
theorem evDith {d : ℕ → Pair} {i : ℕ} (h : Ev E v d diths c m) (h' : Ev E v i (upto 63) c' m') :
    Ev E v (d i) (pairs 70) (ap .get c c') (m + m' + 1 + 14 + 1) :=
  Ev.op .get (k := 14) h h' fun _ _ p q => ⟨by rw [q.1]; exact p.2 i (by have := q.2; omega), by
    have := (upto_sized q).2; rw [wd_eq, show Nat.size 63 = 6 by decide] at this; change 2 * Val.size _ ≤ _; omega⟩
theorem evTell {y : List Bytes} {r : Row} {d : Pair} {c'' m''} (h : Ev E v y (sized (2 ^ 12)) c m) (h' : Ev E v r thin c' m')
    (h'' : Ev E v d (pairs 70) c'' m'') : Ev E v [Disclosure.dither y r d] (many fix 1)
      (.pair (.pair (.num 1) (.pair c (.pair c' (.pair c'' (.num 0))))) (.num 0)) (m + m' + m'' + 9) :=
  (((evTag 1).two (h.two (h'.two (h''.two evEnd)))).two evEnd).mono (r' := fun _ => many fix 1 [Disclosure.dither y r d]) (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, rfl, _, _, rfl, p, _, _, rfl, p', _, _, rfl, p'', rfl⟩, rfl⟩
    exact many.cons ⟨_, _, _, rfl, p, p', p''⟩ (many_nil.2 rfl)) (by norm_num; omega) |>.as fun _ => id
theorem seeds_made (ideal : Bool) : Made (2 ^ 13) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) cs d a u w,
    link β l a → many (upto 63) 64 cs u → (ideal → diths d w) → Cost.Ex E δ (lowPort G β φ ideal) (pair (pair a u) w) (l.discloseSeeds ideal cs d)
      (sized (64 * 520 + 2)) c (2 ^ 36 + 2 ^ 28 + 192 * π + 64 * φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l cs d a u w ha hu hw => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has (many (upto 63) 64) cs u := ⟨hu⟩
    have := (flag_made ideal).spec E
    apply exLe
    · apply exMap (r := many (sized 520) 64)
      · apply exMapM (r := upto 63) Ev.want
        intro z
        apply exShow (a := 1) (e := by decide) (d := by split_ifs <;> simp) evCode
        apply evIte (Ev.test (p := ideal = true ∧ ¬ l.ditherSalt.length = 0) inferInstance (by simp))
        · exact fun e => evTell (evDither k Ev.want evCode) Ev.want
            (evDith (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, hw e.1, le_rfl⟩ Ev.want)
        · exact fun _ => Cost.evNil
      · exact fun _ => Ev.want
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
def part (a : PairStreams) (x : Use × Bool) : Drawn := fun n => if x.2 then (a x.1 n).2.val else (a x.1 n).1.val
theorem part_made : Made 200 fun c => ∀ E a x u w, arc a u → sized 14 x w → Ev E (pair u w) (part a x) drawn c 374000000 := by
  apply Exists.intro; refine ⟨fun E a x u w hu hw => ?_, ?_⟩
  · have : Has (table (table twin)) a u := ⟨hu.1⟩
    have : Has (sized 14) x w := ⟨hw⟩
    apply Ev.le
    · apply Ev.keep (Ev.want (e := a x.1) (r := table twin))
      intro t ht
      unfold part
      generalize a x.1 = y at ht ⊢
      have : Has (table twin) y t := ⟨ht⟩
      exact (ev_fin_fits (r := sized 45) (N := 2 ^ 21) (d := .num (2 ^ 21)) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
        (f := fun n => if x.2 then (y n).2.val else (y n).1.val) fun i =>
        evIte inferInstance (fun _ => evCode) fun _ => evCode).as fun _ p => ⟨p.1, p.2.trans (by norm_num)⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem part_lt (a : PairStreams) (x : Use × Bool) (n) : part a x n < modulus x.2 := by
  unfold part modulus; split_ifs <;> exact ZMod.val_lt _
def told (l : Link G) (i j : Party G) (a : PairStreams) : List Disclosure := spots.map fun x => .draws (l.streamId i j x.1 x.2) (part a x)
theorem told_eq (i j : Party G) (a : PairStreams) : (uses.flatMap fun u => [Disclosure.draws (l.streamId i j u false) fun n => (a u n).1.val,
    .draws (l.streamId i j u true) fun n => (a u n).2.val]) = told l i j a := by
  exact (List.map_flatMap.trans rfl : told l i j a = _).symm
theorem told_made : Made (2 ^ 14) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (l : Link G) i j x a u w z, link β l a → seat i u →
    seat j w → arc x z → Ev E (pair (pair (pair a u) w) z) (told l i j x) (many fix 76) c (28600000000 + 304 * π) := by
  apply Exists.intro; refine ⟨fun E β π L l i j x a u w z ha hu hw hz => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have : Has seat i u := ⟨hu⟩
    have : Has seat j w := ⟨hw⟩
    have K (y : Held (sized 14 : Cost.Rep (Use × Bool))) : Ev E (pair (pair (pair (pair a u) w) z) y.w)
        (Disclosure.draws (l.streamId i j y.a.1 y.a.2) (part x y.a)) fix _ _ :=
      ((evTag 0).two ((evSpot k Ev.want Ev.want Ev.want Ev.want).two ((evAfter (part_made.spec E x y.a z y.w hz y.ok)
        (c' := .pair (.comp .snd .fst) .snd) rfl).two evEnd))).as (by
          rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨rfl, -⟩, _, _, rfl, p, rfl⟩; exact ⟨_, rfl, p, part_lt x y.a⟩)
    have M := Ev.revMap (f := fun y => Disclosure.draws (l.streamId i j y.1 y.2) (part x y)) (spots_made.spec E _) K
    have M' := Ev.revAppend M (Cost.evNil (k := 0))
    rw [List.reverse_reverse, List.append_nil] at M'
    exact M'.le (by norm_num [wd_eq, size_lit]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem evTold {π} [Lends E G k β π] {i j : Party G} {x : PairStreams} {c₁ c₂ c₃ m₁ m₂ m₃} (h : Ev E v l (link β) c m)
    (h₁ : Ev E v i seat c₁ m₁) (h₂ : Ev E v j seat c₂ m₂) (h₃ : Ev E v x arc c₃ m₃) : Ev E v (told l i j x) (many fix 76)
      (.comp (told_made k).code (.pair (.pair (.pair c c₁) c₂) c₃)) (m + m₁ + 1 + m₂ + 1 + m₃ + 1 + (28600000000 + 304 * π) + 1) :=
  (((h.two h₁).two h₂).two h₃).comp (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, p, p₁⟩, p₂⟩, p₃⟩; exact (told_made k).spec E β π l i j x _ _ _ _ p p₁ p₂ p₃)
theorem told_none {i j i' j' : Party G} {a a' : PairStreams} (b : Bool) :
    ∀ x ∈ (if b then told l i j a ++ told l i' j' a' else []), ¬ (x matches .dither ..) = true := by
  intro x e; split_ifs at e; swap; · cases e
  rcases List.mem_append.1 e with e | e <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 e <;> simp
theorem others_le [Fair G] {t : Task G} {i : Party G} (h : t.Ok) (e : i ∈ seats t) : ((seats t).erase i).length ≤ 255 := by
  have := card_old h; have := card_new t
  rw [List.length_erase_of_mem e]; simp only [seats, Task.partyList, Task.receiverList, List.length_append, Finset.length_sort]; omega
theorem partners_le [Fair G] {t : Task G} {i : Party G} (h : t.Ok) (e : i ∈ seats t) : (t.partners i).length ≤ 255 := by
  unfold Task.partners; split_ifs
  exacts [others_le h e, List.length_erase_le.trans ((length_dealers h).trans (by decide))]
theorem keys_made (ideal : Bool) : Made (2 ^ 16) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ (l : Link G) keys a w,
    link β l a → l.party ∈ seats l.task → (ideal → table arcs keys w) → Cost.Ex E δ (lowPort G β φ ideal) (pair a w) (l.discloseKeys ideal keys)
      (sized (255 * 520 + 2)) c (56300000000000 + 155046 * π + 255 * φ.show) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ l keys a w ha hs hw => ?_, ?_⟩
  · have : Has (link β) l a := ⟨ha⟩
    have := (flag_made ideal).spec E
    have K (z : Held (seat (G := G))) (e : ideal = true) : Ev E (pair (pair a w) z.w) (keys z.a) (Cost.both arc arc) _ _ :=
      Ev.op .get (k := 514) (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, hw e, le_rfl⟩ (ev_snd z.ok) fun _ _ p q =>
        ⟨q.1 ▸ (p z.a).1, Nat.mul_le_mul_left 2 q.2⟩
    apply exLe
    · apply exAs (List.flatten <$> (l.task.partners l.party).mapM fun j => safely (.disclose (l.runs j)
        (if ideal then told l l.party j (keys j).1 ++ told l j l.party (keys j).2 else [])))
      · exact congrArg (fun f => List.flatten <$> List.mapM f _) (funext fun j => by rw [← told_eq, ← told_eq])
      apply exMap (r := many (sized 520) 255)
      · apply exMapM (r := seat) ((Ev.want (r := many seat 256)).fewer (partners_le (link_seat ha).1 hs))
        intro z
        apply exShow (a := 76 + 76) (e := by decide) (d := (List.countP_eq_zero.2 (told_none ideal)).trans_le zero_le_one) Ev.want
        apply evIte inferInstance
        · intro e
          have := K z e
          have := evTold k (E := E) (β := β) (l := l) (i := l.party) (j := z.a) (x := (keys z.a).1) (v := pair (pair a w) z.w) Ev.want Ev.want Ev.want Ev.want
          have := evTold k (E := E) (β := β) (l := l) (i := z.a) (j := l.party) (x := (keys z.a).2) (v := pair (pair a w) z.w) Ev.want Ev.want Ev.want Ev.want
          exact Ev.want
        · exact fun _ => Cost.evNil
      · exact fun _ => Ev.want
    · norm_num [wd_eq, size_lit]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Safe
