import Cost.Proof.Flurry.Served
/-! # The simulator's parts for keys: Offer, Open, Finish, Enter and tags -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Acted
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_of sized_num nums nums_zero ev_load ev_store ev_get ev_update ev_code ev_left ev_and ev_not ev_same loadNums storeNums field_made ex_two)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure code_pair code_some sized_of_code code_of_sized rotMod size_nat dig_size writes_mono table_after)
open Cost.Nilas.Core (ev_ite ev_in ev_eq code_fst code_snd code_maybe)
open Cost.Short (ev_both)
open Circuit Shape
variable {F : Form} {α β υ Z : Type} {V : Z → Type} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' k : ℕ}

theorem up2 {x : α} {r : Rep α} {a b : Val} (h : Ev E v x r c m) : Ev E (pair (pair v a) b) x r (.comp (.comp c .fst) .fst) (m + 2 + 2) := ev_left (ev_left h a) b
theorem up3 {x : α} {r : Rep α} {a b d : Val} (h : Ev E v x r c m) : Ev E (pair (pair (pair v a) b) d) x r (.comp (.comp (.comp c .fst) .fst) .fst) (m + 2 + 2 + 2) :=
  ev_left (up2 h) d
theorem up4 {x : α} {r : Rep α} {a b d e : Val} (h : Ev E v x r c m) :
    Ev E (pair (pair (pair (pair v a) b) d) e) x r (.comp (.comp (.comp (.comp c .fst) .fst) .fst) .fst) (m + 2 + 2 + 2 + 2) := up2 (up2 h)
theorem part {x : α} {y : β} [Data α] [Data β] (h : Ev E v x asCode c m) (d : Code) (j : ℕ) (e : run E d (code x) = pure (code y, j) := by rfl) :
    Ev E v y asCode (.comp d c) (m + j + 1) := h.comp fun _ p => ⟨_, j, by rw [show _ = code x from p]; exact e, rfl, le_rfl⟩
section
variable {G : Setting} {y : Key G} (h : Ev E v y asCode c m)
include h
theorem key_grp (g : y.grp.length ≤ 64) : Ev E v y.grp (sized 514) (.comp (.comp .fst .fst) c) (m + 3 + 1) :=
  sized_of_code (part h _ 3) ((bytes_size y.grp).trans_le (by omega))
theorem key_D : Ev E v y.D asCode (.comp (.comp .fst (.comp .snd .fst)) c) (m + 5 + 1) := part h _ 5
theorem key_ds : Ev E v y.ds asCode (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) c) (m + 7 + 1) := part h _ 7
theorem key_kid : Ev E v y.kid (sized 514) (.comp (nth 2) c) (m + 5 + 1) := sized_of_code (part h _ 5) (dig_size _)
theorem key_body : Ev E v y.body cov (.comp covLoad.code (.comp (nth 4) c)) (m + 9 + 1 + 300000 + 1) := (ev_code (part (y := y.body) h (nth 4) 9) (covLoad.spec E _) :)
theorem key_sum : Ev E v y.sum cov (.comp covLoad.code (.comp (nth 5) c)) (m + 11 + 1 + 300000 + 1) := (ev_code (part (y := y.sum) h (nth 5) 11) (covLoad.spec E _) :)
end
variable [hF : Fine F]
theorem key_i {y : Key F.G} (h : Ev E v y asCode c m) : Ev E v y.i (sized 8) (.comp (nth 1) c) (m + 3 + 1) := sized_of_code (part h _ 3) (party_size _)
theorem ev_row [Data α] [s : Cost.Small α k] {f : Party F.G → α} (h : Ev E v f asCode c m) : Ev E v f (table (sized k)) (Range.loaded F.N c) (m + 10000) :=
  ((ev_load few h).as fun _ p i => ⟨p i, p i ▸ s.out _⟩).le (by rw [show Nat.size 128 = 8 by decide +kernel]; omega)
theorem digests_size (f : Party F.G → Dig) : (code f).size ≤ 65921 :=
  (Nilas.size_fn fun i => dig_size (f i)).trans (by have := few (F := F); change F.N * 515 + 1 ≤ _; omega)
theorem share_size (x : Share) : (code x).size ≤ 32001 := (Small.out x).trans (by decide +kernel)
abbrev load5 : Code := (loadNums (5 * 256) 1280 le_rfl (by decide)).code
abbrev store5 : Code := (storeNums (5 * 256) 1280 le_rfl (by decide)).code
omit hF in
theorem ev_load5 {x : Share} (h : Ev E v x asCode c m) : Ev E v x (vec 5) (.comp load5 c) (m + 115240 + 1) := ev_code h ((loadNums _ 1280 le_rfl (by decide)).spec E x)
omit hF in
theorem ev_store5 {x : Share} (h : Ev E v x (vec 5) c m) : Ev E v x (sized 32001) (.comp store5 c) (m + 179240 + 1) :=
  sized_of_code (h.comp ((storeNums _ 1280 le_rfl (by decide)).spec E x)) ((Small.out x).trans (by decide +kernel))
omit hF in
theorem update_two {A B C : Type} [DecidableEq A] [DecidableEq B] (f : A → B → C) (a b) (y : C) :
    (fun e : A × B => update f a (update (f a) b y) e.1 e.2) = update (fun e : A × B => f e.1 e.2) (a, b) y := by
  funext ⟨i, j⟩
  by_cases h : i = a
  · subst h; by_cases h' : j = b <;> simp [h', update]
  · simp [h, update]
omit hF in
theorem next_size {W n : ℕ} {M : Mem F.G} (h : Ev E v M (memory W n) c m) (hn : n < 2 ^ 66) : Ev E v M.next (sized 67) (.comp (nth 0) c) (m + (2 * 0 + 1) + 1) :=
  ev_nth 0 h fun _ p => ⟨p.next.1, p.next.1 ▸ size_nat (k := 66) (p.next.2.trans_lt hn)⟩
abbrev Hosting (F : Form) (V : Z → Type) (υ : Type) := (x : Z ⊕ Own F.G) → υ → Prog (Bytes ⊕ Own F.G) (Plain F.G) (Over F.G V x × υ)
abbrev Owns (w : Hosting F V υ) : Prop := ∀ x, Fixes w (own x) (mine' x)
/-- What a part of the simulator is for all cores and hosts. -/
abbrev ForAll (F : Form) (P : (Z υ : Type) → (V : Z → Type) → Core F.G V → Hosting F V υ → Frame υ → Prop) : Prop :=
  ∀ Z υ V core w X, Owns w → P Z υ V core w X

omit hF in
theorem fee_mono (g : ℕ) {a b : ℕ} (h : a ≤ b) : hashFee g a ≤ hashFee g b := by have := toll_mono g (show a + 2 ^ 10 ≤ b + 2 ^ 10 by omega); unfold hashFee; omega
theorem giveMade : Made 1600 fun c => ForAll F fun Z υ V core w X => ∀ g W n M u y j x s t, memory W n M u → Stores X n n M s t → (code x).size ≤ 2 ^ 17 →
    Ex lib 0 (JP F.G g) (pair (code (y, j, x)) (pair u t)) (sv w (((sim X.A core).give M y j x).run s.1) s.2) (res 300 (Stores X n n M)) c (hashFee g (2 ^ 18) + 15000) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X o g W n M u y j x s t hM hS hx => ?_, ?_⟩
  · let v := pair (code (y, j, x)) (pair u t)
    have Y : Ev lib v y asCode (.comp .fst .fst) 3 := rd _ 3 rfl
    have J : Ev lib v j (sized 8) (.comp .fst (.comp .snd .fst)) 5 := rd _ 5 ⟨rfl, party_size j⟩
    have := toll_mono g (show 514 + (8 + (8 + 2 ^ 17 + 1) + 1) + 1 + 5 + 300 + 2 ^ 10 ≤ 2 ^ 18 + 2 ^ 10 by decide)
    exact (ex_last (looks_pair o M _ _ _) (ex_pair (rd (.comp .fst .snd) 3 hM) (key_i Y) J (ev_tag (y := Paired.tag y.kid y.i j x) 3
      (ev_two (key_kid Y) (ev_two (key_i Y) (ev_two J (rd (.comp .snd (.comp .snd .fst)) 5 ⟨rfl, hx⟩)))) rfl)) fun z =>
        ev_some (k := 258) (rd .snd 1 ⟨z.ok, z.ok ▸ Small.out (α := Tag) _⟩) (rd (.comp .snd (.comp .snd .fst)) 5 hS)).mono (fun _ _ => id) (by unfold hashFee; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem takeMade : Made 1600 fun c => ForAll F fun Z υ V core w X => ∀ g W n M u y j x tag s t, memory W n M u → Stores X n n M s t → (code x).size ≤ 2 ^ 17 →
    Ex lib 0 (JP F.G g) (pair (code (y, j, x, tag)) (pair u t)) (sv w (((sim X.A core).take M y j x tag).run s.1) s.2) (res 10 (Stores X n n M)) c (hashFee g (2 ^ 18) + 16000) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X o g W n M u y j x tag s t hM hS hx => ?_, ?_⟩
  · let v := pair (code (y, j, x, tag)) (pair u t)
    have Y : Ev lib v y asCode (.comp .fst .fst) 3 := rd _ 3 rfl
    have J : Ev lib v j (sized 8) (.comp .fst (.comp .snd .fst)) 5 := rd _ 5 ⟨rfl, party_size j⟩
    have := toll_mono g (show 514 + (8 + (8 + 2 ^ 17 + 1) + 1) + 1 + 5 + 300 + 2 ^ 10 ≤ 2 ^ 18 + 2 ^ 10 by decide)
    exact (ex_looks (looks_pair o M _ _ _) (ex_pair (rd (.comp .fst .snd) 3 hM) (key_i Y) J (ev_tag (y := Paired.tag y.kid j y.i x) 3
      (ev_two (key_kid Y) (ev_two J (ev_two (key_i Y) (rd (.comp .fst (.comp .snd (.comp .snd .fst))) 7 ⟨rfl, hx⟩)))) rfl)) fun z => ex_pure
        (ev_some (ev_same (a := 258) (b := 258) (rd (x := (z.a : Tag)) .snd 1 ⟨z.ok, z.ok ▸ Small.out (α := Tag) _⟩)
          (rd (x := tag) (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 ⟨rfl, Small.out _⟩) code_inj_iff) (rd (.comp .snd (.comp .snd .fst)) 5 hS))).mono
      (fun _ _ => id) (by unfold hashFee; omega)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem sent_size (x : Dig × Cover) : (code x).size ≤ 77325 := by have := dig_size x.1; have := cover_size x.2; change (code x.1).size + (code x.2).size + 1 ≤ _; omega
theorem commitMade : Made 2800 fun c => ForAll F fun Z υ V core w X => ∀ g n M a u y s t, Stores X n n M s t →
    Ex lib 0 (JP F.G g) (pair a (pair u t)) (sv w (((sim X.A core).commit M y).run s.1) s.2) (res (2 ^ 17) (Stores X n n M)) c 1400000 := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X o g n M a u y s t hS => ?_, ?_⟩
  · exact (ex_looks (.up (.unif _)) (sentDraw.spec _ _ _ _) fun z => ex_modify (freshen (rd (.comp .snd (.comp .snd .fst)) 5 hS)
      (sized_of_code (code_fst (ev_snd z.ok)) (dig_size _))) fun y p => ex_pure
        (ev_some (k := 77325) (rd (.comp .snd .fst) 3 ⟨z.ok, z.ok ▸ sent_size _⟩) (ev_snd p))).mono (fun _ _ => id) (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem rowsStore : Made 400 fun c => ∀ E (f : Party F.G → Share) w, table (vec 5) f w → Ev E w f (sized 4100000) c 24000000 := by
  apply Exists.intro
  refine ⟨fun E f w p => ?_, ?_⟩
  · refine (sized_of_code (ev_store few (evTable (N := 128) (s := fun _ => asCode) (f := f) (hn := up_of few E _) (h := fun i =>
      code_of_sized (ev_store5 (ev_get (rd .fst 1 p) (ev_snd i.ok)))))) ((Nilas.size_fn fun i => share_size (f i)).trans ?_)).le (by decide +kernel)
    have := few (F := F); change F.N * 32002 + 1 ≤ _; omega
  · exact Sized.out.trans (by decide +kernel)
theorem offerMade : Made 15000 fun c => ForAll F fun Z υ V core w X => ∀ g W n M u grp i s t, n < 2 ^ 66 → memory W n M u → Stores X n n M s t → grp.length ≤ 64 →
    Ex lib 0 (JP F.G g) (pair (code (grp, i)) (pair u t)) (sv w (((sim X.A core).offer M grp i).run s.1) s.2) (res (2 ^ 23) (Stores X n n M)) c
      (F.N * hashFee g (2 ^ 11) + 2 ^ 37) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X o g W n M u grp i s t hn hM hS hg => ?_, ?_⟩
  · let v := pair (code (grp, i)) (pair u t)
    have M' : Ev lib v M (memory W n) (.comp .fst .snd) 3 := rd _ 3 hM
    have S : Ev lib v s (Stores X n n M) (.comp .snd .snd) 3 := rd _ 3 hS
    have H : Ev lib v grp (sized 514) (.comp .fst .fst) 3 := rd _ 3 ⟨rfl, (bytes_size grp).trans_le (by omega)⟩
    have I : Ev lib v i (sized 8) (.comp .snd .fst) 3 := rd _ 3 ⟨rfl, party_size i⟩
    have := toll_mono g (show 514 + (8 + (8 + 514 + 1) + 1) + 1 + 5 + 300 + 2 ^ 10 ≤ 2 ^ 11 + 2 ^ 10 by decide)
    have main : Ex lib 0 (JP F.G g) v (sv w (((sim X.A core).offer M grp i).run s.1) s.2) (res (2 ^ 23) (Stores X n n M)) _ _ :=
      ex_looks (.up (.unif _)) (sentDraw.spec _ _ _ _) fun z => ex_looks (.each fun j => .ite _ (looks_pair o M _ _ _) (.up (.unif _)))
      (ex_each (r := vec 5) (hashFee g (2 ^ 11)) (m := 640000) fun j => (ex_if (ev_corrupt (ev_snd j.ok))
        (fun _ => (ex_pair (up2 M') (up2 I) (ev_snd j.ok) (ev_tag (y := Paired.deal grp i j.a z.a.1) 0 (ev_two (up2 H) (ev_two (up2 I) (ev_two (ev_snd j.ok)
          (sized_of_code (code_fst (rd (.comp .snd .fst) 3 z.ok)) (dig_size _))))) rfl)).recode fun y => ev_load5 (x := y.a) (ev_id y.ok))
        fun _ => ((field_made (5 * 256) (by decide)).spec _ _ _ _).recode fun y => ev_load5 (ev_id y.ok)).mono (fun _ _ => id) (by unfold hashFee; omega))
      fun us => ex_modify (S := Stores X n n M) (freshen (s := ({ s.1 with points := update s.1.points M.next us.a }, s.2)) (set_field 8 (up2 S)
        (ev_update (ev_field 8 (up2 S) fun _ p => p.points) (next_size (up2 M') hn) (ev_snd us.ok)) ⟨rfl, rfl⟩ fun _ _ f p => { f with points := p })
        (sized_of_code (code_fst (rd (.comp .snd .fst) 3 z.ok)) (dig_size _))) fun y p => ex_pure (ev_some (ev_two (k := 77325) (rd (x := z.a) (.comp .snd (.comp .fst .fst)) 5 ⟨z.ok, z.ok ▸ sent_size _⟩)
          ((((up3 I).two ((rd (x := (0 : Share)) (r := vec 5) (.num 0) 1 (nums_zero _)).two (rd (.comp .snd .fst) 3 us.ok))).comp
            fun _ ⟨_, _, e, a, _, _, e', a', a''⟩ => by rw [e, e', a.1]; exact (padded_made F.N F.T few (hF.out.2.1.trans few)).spec lib i 0 us.a _ _ a' a'').comp (rowsStore.spec lib _)))
          (ev_snd p))
    exact main.mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
omit hF in
theorem looks_base {w : Hosting F V υ} {K} (o : Owns w) (M : Mem F.G) (y g sum) : Looks w K (baseOf M y g sum)
    (each F.G.N (fun j => if j ∈ y.D ∩ F.G.C then pairBy M y.i j (.deal y.grp j y.i (y.ds j)) else pure 0) >>= fun u => pure (sum + ∑ j ∈ y.D ∩ F.G.C, rot (g j) (u j))) :=
  .bind (.each fun j => .ite _ (looks_pair o M _ _ _) (.pure _)) fun _ => .pure _
theorem ev_both_in {S : Finset (Party F.G)} {j : Party F.G} (h : Ev E v (fun j => j ∈ S) (table (sized 2)) c m) (h' : Ev E v j (sized 8) c' m') :
    Ev E v (j ∈ S ∩ F.G.C) (sized 2) (.ite (ap .get c c') (ap .get (fixedSet_made F.N few F.C).code c') (.num 0)) (m + 2 * m' + 10550) :=
  ((ev_and (ev_get h h') (ev_corrupt h')).test mem_inter.symm).le (by omega)
/-- On (the public states, the codes of the key, of the turns and of the sum). -/
theorem baseMade : Made 4500 fun c => ∀ g W n (M : Mem F.G) u (y : Key F.G) (t : Party F.G → ZMod 512) (sum : Share), memory W n M u → y.grp.length ≤ 64 →
    Ex lib 0 (JP F.G g) (pair u (pair (code y) (pair (code t) (code sum))))
      (each F.G.N (fun j => if j ∈ y.D ∩ F.G.C then pairBy M y.i j (.deal y.grp j y.i (y.ds j)) else pure 0) >>= fun u => pure (sum + ∑ j ∈ y.D ∩ F.G.C, rot (t j) (u j)))
      (vec 5) c (F.N * hashFee g (2 ^ 11) + 2 ^ 30) := by
  apply Exists.intro
  refine ⟨fun g W n M u y t sum hM hg => ?_, ?_⟩
  · let v := pair u (pair (code y) (pair (code t) (code sum)))
    have Y : Ev lib v y asCode (.comp .fst .snd) 3 := rd _ 3 rfl
    have := toll_mono g (show 514 + (8 + (8 + 514 + 1) + 1) + 1 + 5 + 300 + 2 ^ 10 ≤ 2 ^ 11 + 2 ^ 10 by decide)
    have main : Ex lib 0 (JP F.G g) v (each F.G.N (fun j => if j ∈ y.D ∩ F.G.C then pairBy M y.i j (.deal y.grp j y.i (y.ds j)) else pure 0) >>= fun u =>
        pure (sum + ∑ j ∈ y.D ∩ F.G.C, rot (t j) (u j))) (vec 5) _ _ := ex_with (ev_set (key_D Y)) fun d D => ex_with (ev_row (k := 514) (key_ds (ev_left Y d))) fun e ds => ex_then
      (ex_each (r := vec 5) (hashFee g (2 ^ 11)) (m := 150000) fun j => (ex_if (ev_both_in (rd (.comp .snd (.comp .fst .fst)) 5 D) (ev_snd j.ok))
        (fun _ => (ex_pair (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 hM) (key_i (up3 Y)) (ev_snd j.ok) (ev_tag (y := Paired.deal y.grp j.a y.i (y.ds j.a)) 0
          (ev_two (key_grp (up3 Y) hg) (ev_two (ev_snd j.ok) (ev_two (key_i (up3 Y)) (ev_get (rd (.comp .snd .fst) 3 ds) (ev_snd j.ok))))) rfl)).recode
          fun y => ev_load5 (x := y.a) (ev_id y.ok)) fun _ => ex_pure (rd (.num 0) 1 (nums_zero _))).mono (fun _ _ => id) (by unfold hashFee; omega))
      fun us => ex_with (ev_row (k := wd 512) (up3 (rd (x := t) (.comp .fst (.comp .snd .snd)) 5 rfl))) fun e' ts => ex_pure
        ((ev_load5 (up4 (rd (x := sum) (.comp .snd (.comp .snd .snd)) 5 rfl))).via (ev_total (fun _ => Iff.rfl)
          (fun j => ev_both_in (rd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 D) (ev_snd j.ok))
          (fun j => (ev_get (rd (.comp .snd .fst) 3 ts) (ev_snd j.ok)).via (ev_get (rd (.comp .snd (.comp .fst .fst)) 5 us.ok) (ev_snd j.ok)) (rotFive.spec lib _ _))
          (addFive.spec lib)) (addFive.spec lib _ _))
    exact main.mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_base {g W n : ℕ} {M : Mem F.G} {y : Key F.G} {t : Party F.G → ZMod 512} {sum : Share} {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ} (h₁ : Ev lib v M (memory W n) c₁ m₁)
    (h₂ : Ev lib v y asCode c₂ m₂) (h₃ : Ev lib v t asCode c₃ m₃) (h₄ : Ev lib v sum asCode c₄ m₄) (hg : y.grp.length ≤ 64) : Ex lib 0 (JP F.G g) v
      (each F.G.N (fun j => if j ∈ y.D ∩ F.G.C then pairBy M y.i j (.deal y.grp j y.i (y.ds j)) else pure 0) >>= fun u => pure (sum + ∑ j ∈ y.D ∩ F.G.C, rot (t j) (u j)))
      (vec 5) (.comp (baseMade (F := F)).code (.pair c₁ (.pair c₂ (.pair c₃ c₄)))) (m₁ + m₂ + m₃ + m₄ + F.N * hashFee g (2 ^ 11) + 2 ^ 30 + 4) :=
  (Ex.from (h₁.two (h₂.two (h₃.two h₄))) fun _ ⟨_, _, e, p, _, _, e', q, _, _, e'', r, s⟩ => by
    rw [e, e', e'', show _ = code y from q, show _ = code t from r, show _ = code sum from s]; exact baseMade.spec g W n M _ y t sum p hg).mono (fun _ _ => id) (by omega)
/-- The input of the tag for a restart. -/
theorem ev_kept {y : Key F.G} {r : Vouch F.G} {b : Share} {B : ℕ} {c₁ c₂ c₃ : Code} {m₁ m₂ m₃ : ℕ} (h₁ : Ev E v y asCode c₁ m₁) (h₂ : Ev E v r (sized B) c₂ m₂)
    (h₃ : Ev E v b (sized 32001) c₃ m₃) (hg : y.grp.length ≤ 64) : Ev E v (y.i, y.grp, r, y.ds, b) (sized (B + 98500))
      (.pair (.comp (nth 1) c₁) (.pair (.comp (.comp .fst .fst) c₁) (.pair c₂ (.pair (.comp (.comp .fst (.comp .snd (.comp .snd .fst))) c₁) c₃)))) (3 * m₁ + m₂ + m₃ + 30) :=
  (ev_two (key_i h₁) (ev_two (key_grp h₁ hg) (ev_two h₂ (ev_two (sized_of_code (key_ds h₁) (digests_size _)) h₃)))).mono (fun _ => sized_le (by omega)) (by omega)
theorem keepMade : Made 7500 fun c => ForAll F fun Z υ V core w X => ∀ g W n M u (κ : ℕ) y r t sum s z, memory W n M u → Stores X n n M s z → (code κ).size ≤ W + 67 →
    y.grp.length ≤ 64 → (code r).size ≤ big W →
    Ex lib 0 (JP F.G g) (pair (code (κ, y, r, t, sum)) (pair u z)) (sv w (((sim X.A core).keep M κ y r t sum).run s.1) s.2) (res 300 (Stores X n n M)) c
      ((F.N + 1) * hashFee g (2 * big W) + 2 ^ 31 + 8 * big W) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X o g W n M u κ y r t sum s z hM hS hκ hg hr => ?_, ?_⟩
  · let v := pair (code (κ, y, r, t, sum)) (pair u z)
    have M' : Ev lib v M (memory W n) (.comp .fst .snd) 3 := rd _ 3 hM
    have S : Ev lib v s (Stores X n n M) (.comp .snd .snd) 3 := rd _ 3 hS
    have Y : Ev lib v y asCode (.comp (nth 1) .fst) 5 := rd _ 5 rfl
    have a := Nat.mul_le_mul_left F.N (show hashFee g (2 ^ 11) ≤ hashFee g (2 * big W) from fee_mono g (by simp only [big]; omega))
    have b := fee_mono g (show big W + 98500 + 5 + 300 ≤ 2 * big W by simp only [big]; omega)
    have main : Ex lib 0 (JP F.G g) v (sv w (((sim X.A core).keep M κ y r t sum).run s.1) s.2) (res 300 (Stores X n n M)) _ _ :=
      ex_looks (looks_base o M y t sum) (ex_base M' Y (rd (.comp (nth 3) .fst) 9 rfl) (rd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) 9 rfl) hg) fun b =>
      ex_with (ev_kept (ev_left Y _) (rd (.comp (nth 2) (.comp .fst .fst)) 9 ⟨rfl, hr⟩) (ev_store5 (ev_snd b.ok)) hg) fun e p => ex_modify (S := Stores X n n M)
        (set_field (s := ({ s.1 with base := update s.1.base κ b.a }, s.2)) 10 (set_field 9 (up2 S) (ev_update (ev_field 9 (up2 S) fun _ p => p.base)
          (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 ⟨rfl, hκ⟩) (rd (.comp .snd .fst) 3 b.ok)) ⟨rfl, rfl⟩ fun _ _ f p => { f with base := p })
          ((ev_field 10 (up2 S) fun _ p => p.kept).insert (s' := (y.i, y.grp, r, y.ds, b.a) :: s.1.kept) (ev_snd p) (by simp)) ⟨rfl, rfl⟩ fun _ _ f p => { f with kept := p })
        fun y' p' => ex_last (looks_pair o M _ _ _) (ex_pair (up3 M') (key_i (up3 Y)) (key_i (up3 Y))
          (ev_tag (y := Paired.keep y.i y.grp r y.ds b.a) 1 (rd (.comp .snd .fst) 3 p) rfl)) fun x =>
          ev_some (k := 258) (rd .snd 1 ⟨x.ok, x.ok ▸ Small.out (α := Tag) _⟩) (rd (.comp .snd .fst) 3 p')
    exact main.mono (fun _ _ => id) (by rw [Nat.add_mul]; simp only [big] at *; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem enterMade : Made 8000 fun c => ForAll F fun Z υ V core w X => ∀ g W n M u (κ : ℕ) y r t sum tag s z, memory W n M u → Stores X n n M s z → (code κ).size ≤ W + 67 →
    y.grp.length ≤ 64 → (code r).size ≤ big W →
    Ex lib 0 (JP F.G g) (pair (code (κ, y, r, t, sum, tag)) (pair u z)) (sv w (((sim X.A core).enter M κ y r t sum tag).run s.1) s.2) (res 600 (Stores X n n M)) c
      ((F.N + 1) * hashFee g (2 * big W) + 2 ^ 31 + 8 * big W) := by
  apply Exists.intro
  refine ⟨fun Z υ V core w X o g W n M u κ y r t sum tag s z hM hS hκ hg hr => ?_, ?_⟩
  · let v := pair (code (κ, y, r, t, sum, tag)) (pair u z)
    have M' : Ev lib v M (memory W n) (.comp .fst .snd) 3 := rd _ 3 hM
    have S : Ev lib v s (Stores X n n M) (.comp .snd .snd) 3 := rd _ 3 hS
    have Y : Ev lib v y asCode (.comp (nth 1) .fst) 5 := rd _ 5 rfl
    have a := Nat.mul_le_mul_left F.N (show hashFee g (2 ^ 11) ≤ hashFee g (2 * big W) from fee_mono g (by simp only [big]; omega))
    have b := fee_mono g (show big W + 98500 + 5 + 300 ≤ 2 * big W by simp only [big]; omega)
    have main : Ex lib 0 (JP F.G g) v (sv w (((sim X.A core).enter M κ y r t sum tag).run s.1) s.2) (res 600 (Stores X n n M)) _ _ :=
      ex_looks (looks_base o M y t sum) (ex_base M' Y (rd (.comp (nth 3) .fst) 9 rfl) (rd (.comp (nth 4) .fst) 11 rfl) hg) fun b =>
      ex_with (ev_kept (ev_left Y _) (rd (.comp (nth 2) (.comp .fst .fst)) 9 ⟨rfl, hr⟩) (ev_store5 (ev_snd b.ok)) hg) fun e p => ex_get (ex_looks (looks_pair o M _ _ _)
        (ex_pair (up2 M') (key_i (up2 Y)) (key_i (up2 Y)) (ev_tag (y := Paired.keep y.i y.grp r y.ds b.a) 1 (ev_snd p) rfl)) fun x => ex_test
        (ev_and (evMem (h := ev_field 10 (up3 S) fun _ p => p.kept) (h' := rd (.comp .snd .fst) 3 p)) (ev_same (a := 258) (b := 258)
          (rd (x := (x.a : Tag)) .snd 1 ⟨x.ok, x.ok ▸ Small.out (α := Tag) _⟩)
          (up3 (rd (x := tag) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 ⟨rfl, Small.out _⟩)) code_inj_iff))
        (fun _ => ex_modify (S := Stores X n n M) (set_field 9 (up3 S) (ev_update (ev_field 9 (up3 S) fun _ p => p.base) (up3 (rd (.comp .fst .fst) 3 ⟨rfl, hκ⟩)) (rd (.comp .snd (.comp .fst .fst)) 5 b.ok))
          ⟨rfl, rfl⟩ fun _ _ f p => { f with base := p }) fun y' p' => ex_last (.up (.unif _)) ((bytes_fixed 64).spec lib 0 _ _ _ _) fun d =>
          ev_some (ev_snd d.ok) (rd (.comp .snd .fst) 3 p')) (ev_none (up3 S)))
    exact main.mono (fun _ _ => id) (by
            rw [Nat.add_mul, show wd 64 = 8 by decide +kernel]; simp only [big] at *; omega)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Flurry.Acted
