import LedgerRules.QuadSlotBytes
/-! The tag rows of the child (adders and rotations) compute finB, the last block of H_nf. -/
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LedgerRules.ChainCircuits.ChildWeights
open ByteBridge
def half (T : Nat → U) (h : Nat) : UInt32 := if h % 2 = 0 then lo (T (240 + h/2)) else hi (T (240 + h/2))
def adds : List (Nat × Nat × Nat) := [
  (97,329,85),(98,90,86),(99,91,87),(100,92,88),(101,95,353),(102,96,355),(103,93,357),(104,94,359),(105,97,354),(106,98,356),(107,99,358),(108,100,360),
  (109,101,361),(110,102,363),(111,103,365),(112,104,367),(113,105,364),(114,106,366),(115,107,368),(116,108,362),(117,111,369),(118,112,371),(119,109,373),(120,110,375),
  (121,113,370),(122,114,372),(123,115,374),(124,116,376),(125,117,377),(126,118,379),(127,119,381),(128,120,383),(129,121,384),(130,122,378),(131,123,380),(132,124,382),
  (133,127,385),(134,128,387),(135,125,389),(136,126,391),(137,129,386),(138,130,388),(139,330,390),(140,132,392),(141,133,393),(142,134,395),(143,135,397),(144,136,399),
  (145,137,396),(146,138,398),(147,139,400),(148,140,394),(149,143,401),(150,144,403),(151,141,405),(152,142,407),(153,145,402),(154,146,404),(155,147,406),(156,148,408),
  (157,149,409),(158,150,411),(159,151,413),(160,152,415),(161,153,416),(162,154,410),(163,155,412),(164,156,414),(165,159,417),(166,160,419),(167,157,421),(168,158,423),
  (169,161,418),(170,162,420),(171,163,422),(172,164,424),(173,165,425),(174,166,427),(175,167,429),(176,168,431),(177,169,428),(178,170,430),(179,171,432),(180,172,426),
  (181,175,433),(182,176,435),(183,173,437),(184,174,439),(185,177,434),(186,331,436),(187,179,438),(188,180,440),(189,181,441),(190,182,443),(191,183,445),(192,184,447),
  (193,185,448),(194,186,442),(195,187,444),(196,188,446),(197,191,449),(198,192,451),(199,189,453),(200,190,455),(201,193,450),(202,194,452),(203,195,454),(204,196,456),
  (205,197,457),(206,198,459),(207,199,461),(208,200,463),(209,201,460),(210,202,462),(211,203,464),(212,204,458),(213,207,465),(214,208,467),(215,205,469),(216,206,471),
  (217,332,466),(218,210,468),(219,211,470),(220,212,472),(221,213,473),(222,214,475),(223,215,477),(224,216,479),(225,217,480),(226,218,474),(227,219,476),(228,220,478),
  (229,223,481),(230,224,483),(231,221,485),(232,222,487),(233,225,482),(234,226,484),(235,227,486),(236,228,488),(237,229,489),(238,230,491),(239,231,493),(240,232,495),
  (241,233,492),(242,234,494),(243,333,496),(244,236,490),(245,239,497),(246,240,499),(247,237,501),(248,238,503),(249,241,498),(250,242,500),(251,243,502),(252,244,504),
  (253,245,505),(254,246,507),(255,247,509),(256,248,511),(257,249,512),(258,250,506),(259,251,508),(260,252,510),(261,255,513),(262,256,515),(263,253,517),(264,254,519),
  (265,257,514),(266,258,516),(267,259,518),(268,260,520),(269,261,521),(270,262,523),(271,263,525),(272,264,527),(273,265,524),(274,334,526),(275,267,528),(276,268,522),
  (277,271,529),(278,272,531),(279,269,533),(280,270,535),(281,273,530),(282,274,532),(283,275,534),(284,276,536),(285,277,537),(286,278,539),(287,279,541),(288,280,543),
  (289,281,544),(290,282,538),(291,283,540),(292,284,542),(293,287,545),(294,288,547),(295,285,549),(296,286,551),(297,289,546),(298,335,548),(299,291,550),(300,292,552),
  (301,293,553),(302,294,555),(303,295,557),(304,296,559),(305,297,556),(306,298,558),(307,299,560),(308,300,554),(309,303,561),(310,304,563),(311,301,565),(312,302,567),
  (313,305,562),(314,306,564),(315,307,566),(316,308,568),(317,309,569),(318,310,571),(319,311,573),(320,312,575),(321,0,576),(322,0,570),(323,0,572),(324,0,574),
  (325,0,577),(326,0,578),(327,0,579),(328,0,580),(329,89,63),(330,131,64),(331,178,63),(332,209,64),(333,235,63),(334,266,64),(335,290,63),(336,0,0)]
def nodes : List (Nat × Nat × Nat × Nat) := [
  (353,81,97,16),(354,85,101,12),(355,82,98,16),(356,86,102,12),(357,83,99,16),(358,87,103,12),(359,84,100,16),(360,88,104,12),(361,353,105,8),(362,354,109,7),(363,355,106,8),(364,356,110,7),
  (365,357,107,8),(366,358,111,7),(367,359,108,8),(368,360,112,7),(369,367,113,16),(370,364,117,12),(371,361,114,16),(372,366,118,12),(373,363,115,16),(374,368,119,12),(375,365,116,16),(376,362,120,12),
  (377,369,121,8),(378,370,125,7),(379,371,122,8),(380,372,126,7),(381,373,123,8),(382,374,127,7),(383,375,124,8),(384,376,128,7),(385,379,129,16),(386,384,133,12),(387,381,130,16),(388,378,134,12),
  (389,383,131,16),(390,380,135,12),(391,377,132,16),(392,382,136,12),(393,385,137,8),(394,386,141,7),(395,387,138,8),(396,388,142,7),(397,389,139,8),(398,390,143,7),(399,391,140,8),(400,392,144,7),
  (401,399,145,16),(402,396,149,12),(403,393,146,16),(404,398,150,12),(405,395,147,16),(406,400,151,12),(407,397,148,16),(408,394,152,12),(409,401,153,8),(410,402,157,7),(411,403,154,8),(412,404,158,7),
  (413,405,155,8),(414,406,159,7),(415,407,156,8),(416,408,160,7),(417,411,161,16),(418,416,165,12),(419,413,162,16),(420,410,166,12),(421,415,163,16),(422,412,167,12),(423,409,164,16),(424,414,168,12),
  (425,417,169,8),(426,418,173,7),(427,419,170,8),(428,420,174,7),(429,421,171,8),(430,422,175,7),(431,423,172,8),(432,424,176,7),(433,431,177,16),(434,428,181,12),(435,425,178,16),(436,430,182,12),
  (437,427,179,16),(438,432,183,12),(439,429,180,16),(440,426,184,12),(441,433,185,8),(442,434,189,7),(443,435,186,8),(444,436,190,7),(445,437,187,8),(446,438,191,7),(447,439,188,8),(448,440,192,7),
  (449,443,193,16),(450,448,197,12),(451,445,194,16),(452,442,198,12),(453,447,195,16),(454,444,199,12),(455,441,196,16),(456,446,200,12),(457,449,201,8),(458,450,205,7),(459,451,202,8),(460,452,206,7),
  (461,453,203,8),(462,454,207,7),(463,455,204,8),(464,456,208,7),(465,463,209,16),(466,460,213,12),(467,457,210,16),(468,462,214,12),(469,459,211,16),(470,464,215,12),(471,461,212,16),(472,458,216,12),
  (473,465,217,8),(474,466,221,7),(475,467,218,8),(476,468,222,7),(477,469,219,8),(478,470,223,7),(479,471,220,8),(480,472,224,7),(481,475,225,16),(482,480,229,12),(483,477,226,16),(484,474,230,12),
  (485,479,227,16),(486,476,231,12),(487,473,228,16),(488,478,232,12),(489,481,233,8),(490,482,237,7),(491,483,234,8),(492,484,238,7),(493,485,235,8),(494,486,239,7),(495,487,236,8),(496,488,240,7),
  (497,495,241,16),(498,492,245,12),(499,489,242,16),(500,494,246,12),(501,491,243,16),(502,496,247,12),(503,493,244,16),(504,490,248,12),(505,497,249,8),(506,498,253,7),(507,499,250,8),(508,500,254,7),
  (509,501,251,8),(510,502,255,7),(511,503,252,8),(512,504,256,7),(513,507,257,16),(514,512,261,12),(515,509,258,16),(516,506,262,12),(517,511,259,16),(518,508,263,12),(519,505,260,16),(520,510,264,12),
  (521,513,265,8),(522,514,269,7),(523,515,266,8),(524,516,270,7),(525,517,267,8),(526,518,271,7),(527,519,268,8),(528,520,272,7),(529,527,273,16),(530,524,277,12),(531,521,274,16),(532,526,278,12),
  (533,523,275,16),(534,528,279,12),(535,525,276,16),(536,522,280,12),(537,529,281,8),(538,530,285,7),(539,531,282,8),(540,532,286,7),(541,533,283,8),(542,534,287,7),(543,535,284,8),(544,536,288,7),
  (545,539,289,16),(546,544,293,12),(547,541,290,16),(548,538,294,12),(549,543,291,16),(550,540,295,12),(551,537,292,16),(552,542,296,12),(553,545,297,8),(554,546,301,7),(555,547,298,8),(556,548,302,7),
  (557,549,299,8),(558,550,303,7),(559,551,300,8),(560,552,304,7),(561,559,305,16),(562,556,309,12),(563,553,306,16),(564,558,310,12),(565,555,307,16),(566,560,311,12),(567,557,308,16),(568,554,312,12),
  (569,561,313,8),(570,562,317,7),(571,563,314,8),(572,564,318,7),(573,565,315,8),(574,566,319,7),(575,567,316,8),(576,568,320,7),(577,571,321,16),(578,573,322,16),(579,575,323,16),(580,569,324,16)]

def AddRow (s p q : UInt32) : Prop := ((s ^^^ q) <<< 1 &&& (s ^^^ p) <<< 1) = (s ^^^ p ^^^ q) ^^^ (s ^^^ p ^^^ q) <<< 1
def Adds (T : Nat → U) : Prop := ∃ v : Nat → UInt32, v 0 = 0 ∧ (∀ h < 352, v (h+1) = half T h) ∧
  (∀ e ∈ nodes, v e.1 = ByteBridge.ror (v e.2.1 ^^^ v e.2.2.1) (.ofNat e.2.2.2)) ∧ ∀ e ∈ adds, AddRow (v e.1) (v e.2.1) (v e.2.2)

theorem add_bv {s p q : BitVec 32} (h : ((s ^^^ q) <<< 1 &&& (s ^^^ p) <<< 1) = (s ^^^ p ^^^ q) ^^^ (s ^^^ p ^^^ q) <<< 1) :
    s = p + q := by
  have k : ∀ i, i < 32 → (s.getLsbD i ^^ p.getLsbD i ^^ q.getLsbD i) = BitVec.carry i p q false := by
    intro i
    induction i with
    | zero =>
      intro _
      have := congrArg (·.getLsbD 0) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Nat.zero_lt_one, decide_true, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.xor_false] at this
      rw [← this, BitVec.carry_zero]
    | succ i ih =>
      intro l
      have := congrArg (·.getLsbD (i+1)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, l, decide_true, show ¬ i + 1 < 1 by omega,
        decide_false, Bool.not_false, Bool.true_and, Bool.and_self, Nat.add_sub_cancel] at this
      rw [BitVec.carry_succ, ← ih (by omega)]
      revert this
      generalize (s.getLsbD (i+1) ^^ p.getLsbD (i+1) ^^ q.getLsbD (i+1)) = z
      cases s.getLsbD i <;> cases p.getLsbD i <;> cases q.getLsbD i <;> cases z <;> decide
  refine BitVec.eq_of_getLsbD_eq fun i l => ?_
  rw [BitVec.getLsbD_add l, ← k i l]
  cases s.getLsbD i <;> cases p.getLsbD i <;> cases q.getLsbD i <;> rfl
theorem AddRow.eq {s p q : UInt32} (h : AddRow s p q) : s = p + q :=
  UInt32.eq_of_toBitVec_eq (add_bv (congrArg UInt32.toBitVec h))

theorem c64 {i : Nat} (h : i < 64) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
theorem c32 {i : Nat} (h : i < 32) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
theorem mod32 (x : BitVec 64) : x % 4294967296#64 = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp; omega
theorem pk_xor (x y : U) : x ^^^ y = pk (lo x ^^^ lo y) (hi x ^^^ hi y) := by
  refine UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i l => ?_)
  rcases c64 l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pk, lo, hi, mod32]
theorem pk_rot (x : U) : ((x &&& 0x0000ffff0000ffff) <<< 16) ^^^ ((x &&& 0xffff0000ffff0000) >>> 16) =
    pk (ror (lo x) 16) (ror (hi x) 16) := by
  refine UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i l => ?_)
  rcases c64 l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pk, lo, hi, ror, mod32, -BitVec.getLsbD_eq_getElem]
theorem ror2 (x : UInt32) : ror (ror x 16) 16 = x := by
  refine UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i l => ?_)
  rcases c32 l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ror]
theorem lo_ww (w : U) : lo (w ^^^ w <<< 32) = lo w := by
  refine UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i l => ?_)
  rcases c32 l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lo]
theorem hi_ww (w : U) : hi (w ^^^ w <<< 32) = hi w ^^^ lo w := by
  refine UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i l => ?_)
  rcases c32 l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lo, hi]
theorem hi_zero {w : U} (h : w.toNat < 2^32) : hi w = 0 := by
  simp [hi, ← UInt32.toNat_inj, Nat.shiftRight_eq_div_pow]; omega

theorem z0 {s p q : UInt32} (h : s = p + q) : s = p + q + 0 := by simp [h]
theorem zw {s t p q u m : UInt32} (a : t = p + u) (e : u = m) (b : s = t + q) : s = p + q + m := by
  rw [b, a, e, UInt32.add_assoc, UInt32.add_comm m, UInt32.add_assoc]
theorem g_eq {a b c d x y a1 d1 c1 b1 a2 d2 c2 b2 : UInt32} (h1 : a1 = a + b + x) (h2 : d1 = ror (d ^^^ a1) (.ofNat 16))
    (h3 : c1 = c + d1) (h4 : b1 = ror (b ^^^ c1) (.ofNat 12)) (h5 : a2 = a1 + b1 + y) (h6 : d2 = ror (d1 ^^^ a2) (.ofNat 8))
    (h7 : c2 = c1 + d2) (h8 : b2 = ror (b1 ^^^ c2) (.ofNat 7)) : gU a b c d x y = (a2, b2, c2, d2) := by
  subst h1 h2 h3 h4 h5 h6 h7 h8; rfl
section
variable {v : Nat → UInt32} {m : UInt32} (N : ∀ e ∈ nodes, v e.1 = ByteBridge.ror (v e.2.1 ^^^ v e.2.2.1) (.ofNat e.2.2.2))
  (A : ∀ e ∈ adds, v e.1 = v e.2.1 + v e.2.2) (w0 : v 63 = m) (w1 : v 64 = m)
include N A w0 w1
set_option linter.unusedSectionVars false
theorem r0 : rnd ⟨v 89, v 90, v 91, v 92, v 85, v 86, v 87, v 88, v 95, v 96, v 93, v 94, v 81, v 82, v 83, v 84⟩ ⟨m, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
    ⟨v 121, v 122, v 123, v 124, v 384, v 378, v 380, v 382, v 127, v 128, v 125, v 126, v 379, v 381, v 383, v 377⟩ := by
  have g0 := g_eq (zw (A (329,89,63) (List.mem_of_getElem? (i := 232) rfl)) w0 (A (97,329,85) (List.mem_of_getElem? (i := 0) rfl)))
    (N (353,81,97,16) (List.mem_of_getElem? (i := 0) rfl))
    (A (101,95,353) (List.mem_of_getElem? (i := 4) rfl))
    (N (354,85,101,12) (List.mem_of_getElem? (i := 1) rfl))
    (z0 (A (105,97,354) (List.mem_of_getElem? (i := 8) rfl)))
    (N (361,353,105,8) (List.mem_of_getElem? (i := 8) rfl))
    (A (109,101,361) (List.mem_of_getElem? (i := 12) rfl))
    (N (362,354,109,7) (List.mem_of_getElem? (i := 9) rfl))
  have g1 := g_eq (z0 (A (98,90,86) (List.mem_of_getElem? (i := 1) rfl)))
    (N (355,82,98,16) (List.mem_of_getElem? (i := 2) rfl))
    (A (102,96,355) (List.mem_of_getElem? (i := 5) rfl))
    (N (356,86,102,12) (List.mem_of_getElem? (i := 3) rfl))
    (z0 (A (106,98,356) (List.mem_of_getElem? (i := 9) rfl)))
    (N (363,355,106,8) (List.mem_of_getElem? (i := 10) rfl))
    (A (110,102,363) (List.mem_of_getElem? (i := 13) rfl))
    (N (364,356,110,7) (List.mem_of_getElem? (i := 11) rfl))
  have g2 := g_eq (z0 (A (99,91,87) (List.mem_of_getElem? (i := 2) rfl)))
    (N (357,83,99,16) (List.mem_of_getElem? (i := 4) rfl))
    (A (103,93,357) (List.mem_of_getElem? (i := 6) rfl))
    (N (358,87,103,12) (List.mem_of_getElem? (i := 5) rfl))
    (z0 (A (107,99,358) (List.mem_of_getElem? (i := 10) rfl)))
    (N (365,357,107,8) (List.mem_of_getElem? (i := 12) rfl))
    (A (111,103,365) (List.mem_of_getElem? (i := 14) rfl))
    (N (366,358,111,7) (List.mem_of_getElem? (i := 13) rfl))
  have g3 := g_eq (z0 (A (100,92,88) (List.mem_of_getElem? (i := 3) rfl)))
    (N (359,84,100,16) (List.mem_of_getElem? (i := 6) rfl))
    (A (104,94,359) (List.mem_of_getElem? (i := 7) rfl))
    (N (360,88,104,12) (List.mem_of_getElem? (i := 7) rfl))
    (z0 (A (108,100,360) (List.mem_of_getElem? (i := 11) rfl)))
    (N (367,359,108,8) (List.mem_of_getElem? (i := 14) rfl))
    (A (112,104,367) (List.mem_of_getElem? (i := 15) rfl))
    (N (368,360,112,7) (List.mem_of_getElem? (i := 15) rfl))
  have g4 := g_eq (z0 (A (113,105,364) (List.mem_of_getElem? (i := 16) rfl)))
    (N (369,367,113,16) (List.mem_of_getElem? (i := 16) rfl))
    (A (117,111,369) (List.mem_of_getElem? (i := 20) rfl))
    (N (370,364,117,12) (List.mem_of_getElem? (i := 17) rfl))
    (z0 (A (121,113,370) (List.mem_of_getElem? (i := 24) rfl)))
    (N (377,369,121,8) (List.mem_of_getElem? (i := 24) rfl))
    (A (125,117,377) (List.mem_of_getElem? (i := 28) rfl))
    (N (378,370,125,7) (List.mem_of_getElem? (i := 25) rfl))
  have g5 := g_eq (z0 (A (114,106,366) (List.mem_of_getElem? (i := 17) rfl)))
    (N (371,361,114,16) (List.mem_of_getElem? (i := 18) rfl))
    (A (118,112,371) (List.mem_of_getElem? (i := 21) rfl))
    (N (372,366,118,12) (List.mem_of_getElem? (i := 19) rfl))
    (z0 (A (122,114,372) (List.mem_of_getElem? (i := 25) rfl)))
    (N (379,371,122,8) (List.mem_of_getElem? (i := 26) rfl))
    (A (126,118,379) (List.mem_of_getElem? (i := 29) rfl))
    (N (380,372,126,7) (List.mem_of_getElem? (i := 27) rfl))
  have g6 := g_eq (z0 (A (115,107,368) (List.mem_of_getElem? (i := 18) rfl)))
    (N (373,363,115,16) (List.mem_of_getElem? (i := 20) rfl))
    (A (119,109,373) (List.mem_of_getElem? (i := 22) rfl))
    (N (374,368,119,12) (List.mem_of_getElem? (i := 21) rfl))
    (z0 (A (123,115,374) (List.mem_of_getElem? (i := 26) rfl)))
    (N (381,373,123,8) (List.mem_of_getElem? (i := 28) rfl))
    (A (127,119,381) (List.mem_of_getElem? (i := 30) rfl))
    (N (382,374,127,7) (List.mem_of_getElem? (i := 29) rfl))
  have g7 := g_eq (z0 (A (116,108,362) (List.mem_of_getElem? (i := 19) rfl)))
    (N (375,365,116,16) (List.mem_of_getElem? (i := 22) rfl))
    (A (120,110,375) (List.mem_of_getElem? (i := 23) rfl))
    (N (376,362,120,12) (List.mem_of_getElem? (i := 23) rfl))
    (z0 (A (124,116,376) (List.mem_of_getElem? (i := 27) rfl)))
    (N (383,375,124,8) (List.mem_of_getElem? (i := 30) rfl))
    (A (128,120,383) (List.mem_of_getElem? (i := 31) rfl))
    (N (384,376,128,7) (List.mem_of_getElem? (i := 31) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r1 : rnd ⟨v 121, v 122, v 123, v 124, v 384, v 378, v 380, v 382, v 127, v 128, v 125, v 126, v 379, v 381, v 383, v 377⟩ ⟨0, 0, 0, 0, 0, m, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
    ⟨v 153, v 154, v 155, v 156, v 416, v 410, v 412, v 414, v 159, v 160, v 157, v 158, v 411, v 413, v 415, v 409⟩ := by
  have g0 := g_eq (z0 (A (129,121,384) (List.mem_of_getElem? (i := 32) rfl)))
    (N (385,379,129,16) (List.mem_of_getElem? (i := 32) rfl))
    (A (133,127,385) (List.mem_of_getElem? (i := 36) rfl))
    (N (386,384,133,12) (List.mem_of_getElem? (i := 33) rfl))
    (z0 (A (137,129,386) (List.mem_of_getElem? (i := 40) rfl)))
    (N (393,385,137,8) (List.mem_of_getElem? (i := 40) rfl))
    (A (141,133,393) (List.mem_of_getElem? (i := 44) rfl))
    (N (394,386,141,7) (List.mem_of_getElem? (i := 41) rfl))
  have g1 := g_eq (z0 (A (130,122,378) (List.mem_of_getElem? (i := 33) rfl)))
    (N (387,381,130,16) (List.mem_of_getElem? (i := 34) rfl))
    (A (134,128,387) (List.mem_of_getElem? (i := 37) rfl))
    (N (388,378,134,12) (List.mem_of_getElem? (i := 35) rfl))
    (z0 (A (138,130,388) (List.mem_of_getElem? (i := 41) rfl)))
    (N (395,387,138,8) (List.mem_of_getElem? (i := 42) rfl))
    (A (142,134,395) (List.mem_of_getElem? (i := 45) rfl))
    (N (396,388,142,7) (List.mem_of_getElem? (i := 43) rfl))
  have g2 := g_eq (z0 (A (131,123,380) (List.mem_of_getElem? (i := 34) rfl)))
    (N (389,383,131,16) (List.mem_of_getElem? (i := 36) rfl))
    (A (135,125,389) (List.mem_of_getElem? (i := 38) rfl))
    (N (390,380,135,12) (List.mem_of_getElem? (i := 37) rfl))
    (zw (A (330,131,64) (List.mem_of_getElem? (i := 233) rfl)) w1 (A (139,330,390) (List.mem_of_getElem? (i := 42) rfl)))
    (N (397,389,139,8) (List.mem_of_getElem? (i := 44) rfl))
    (A (143,135,397) (List.mem_of_getElem? (i := 46) rfl))
    (N (398,390,143,7) (List.mem_of_getElem? (i := 45) rfl))
  have g3 := g_eq (z0 (A (132,124,382) (List.mem_of_getElem? (i := 35) rfl)))
    (N (391,377,132,16) (List.mem_of_getElem? (i := 38) rfl))
    (A (136,126,391) (List.mem_of_getElem? (i := 39) rfl))
    (N (392,382,136,12) (List.mem_of_getElem? (i := 39) rfl))
    (z0 (A (140,132,392) (List.mem_of_getElem? (i := 43) rfl)))
    (N (399,391,140,8) (List.mem_of_getElem? (i := 46) rfl))
    (A (144,136,399) (List.mem_of_getElem? (i := 47) rfl))
    (N (400,392,144,7) (List.mem_of_getElem? (i := 47) rfl))
  have g4 := g_eq (z0 (A (145,137,396) (List.mem_of_getElem? (i := 48) rfl)))
    (N (401,399,145,16) (List.mem_of_getElem? (i := 48) rfl))
    (A (149,143,401) (List.mem_of_getElem? (i := 52) rfl))
    (N (402,396,149,12) (List.mem_of_getElem? (i := 49) rfl))
    (z0 (A (153,145,402) (List.mem_of_getElem? (i := 56) rfl)))
    (N (409,401,153,8) (List.mem_of_getElem? (i := 56) rfl))
    (A (157,149,409) (List.mem_of_getElem? (i := 60) rfl))
    (N (410,402,157,7) (List.mem_of_getElem? (i := 57) rfl))
  have g5 := g_eq (z0 (A (146,138,398) (List.mem_of_getElem? (i := 49) rfl)))
    (N (403,393,146,16) (List.mem_of_getElem? (i := 50) rfl))
    (A (150,144,403) (List.mem_of_getElem? (i := 53) rfl))
    (N (404,398,150,12) (List.mem_of_getElem? (i := 51) rfl))
    (z0 (A (154,146,404) (List.mem_of_getElem? (i := 57) rfl)))
    (N (411,403,154,8) (List.mem_of_getElem? (i := 58) rfl))
    (A (158,150,411) (List.mem_of_getElem? (i := 61) rfl))
    (N (412,404,158,7) (List.mem_of_getElem? (i := 59) rfl))
  have g6 := g_eq (z0 (A (147,139,400) (List.mem_of_getElem? (i := 50) rfl)))
    (N (405,395,147,16) (List.mem_of_getElem? (i := 52) rfl))
    (A (151,141,405) (List.mem_of_getElem? (i := 54) rfl))
    (N (406,400,151,12) (List.mem_of_getElem? (i := 53) rfl))
    (z0 (A (155,147,406) (List.mem_of_getElem? (i := 58) rfl)))
    (N (413,405,155,8) (List.mem_of_getElem? (i := 60) rfl))
    (A (159,151,413) (List.mem_of_getElem? (i := 62) rfl))
    (N (414,406,159,7) (List.mem_of_getElem? (i := 61) rfl))
  have g7 := g_eq (z0 (A (148,140,394) (List.mem_of_getElem? (i := 51) rfl)))
    (N (407,397,148,16) (List.mem_of_getElem? (i := 54) rfl))
    (A (152,142,407) (List.mem_of_getElem? (i := 55) rfl))
    (N (408,394,152,12) (List.mem_of_getElem? (i := 55) rfl))
    (z0 (A (156,148,408) (List.mem_of_getElem? (i := 59) rfl)))
    (N (415,407,156,8) (List.mem_of_getElem? (i := 62) rfl))
    (A (160,152,415) (List.mem_of_getElem? (i := 63) rfl))
    (N (416,408,160,7) (List.mem_of_getElem? (i := 63) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r2 : rnd ⟨v 153, v 154, v 155, v 156, v 416, v 410, v 412, v 414, v 159, v 160, v 157, v 158, v 411, v 413, v 415, v 409⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m, 0, 0, 0, 0⟩ =
    ⟨v 185, v 186, v 187, v 188, v 448, v 442, v 444, v 446, v 191, v 192, v 189, v 190, v 443, v 445, v 447, v 441⟩ := by
  have g0 := g_eq (z0 (A (161,153,416) (List.mem_of_getElem? (i := 64) rfl)))
    (N (417,411,161,16) (List.mem_of_getElem? (i := 64) rfl))
    (A (165,159,417) (List.mem_of_getElem? (i := 68) rfl))
    (N (418,416,165,12) (List.mem_of_getElem? (i := 65) rfl))
    (z0 (A (169,161,418) (List.mem_of_getElem? (i := 72) rfl)))
    (N (425,417,169,8) (List.mem_of_getElem? (i := 72) rfl))
    (A (173,165,425) (List.mem_of_getElem? (i := 76) rfl))
    (N (426,418,173,7) (List.mem_of_getElem? (i := 73) rfl))
  have g1 := g_eq (z0 (A (162,154,410) (List.mem_of_getElem? (i := 65) rfl)))
    (N (419,413,162,16) (List.mem_of_getElem? (i := 66) rfl))
    (A (166,160,419) (List.mem_of_getElem? (i := 69) rfl))
    (N (420,410,166,12) (List.mem_of_getElem? (i := 67) rfl))
    (z0 (A (170,162,420) (List.mem_of_getElem? (i := 73) rfl)))
    (N (427,419,170,8) (List.mem_of_getElem? (i := 74) rfl))
    (A (174,166,427) (List.mem_of_getElem? (i := 77) rfl))
    (N (428,420,174,7) (List.mem_of_getElem? (i := 75) rfl))
  have g2 := g_eq (z0 (A (163,155,412) (List.mem_of_getElem? (i := 66) rfl)))
    (N (421,415,163,16) (List.mem_of_getElem? (i := 68) rfl))
    (A (167,157,421) (List.mem_of_getElem? (i := 70) rfl))
    (N (422,412,167,12) (List.mem_of_getElem? (i := 69) rfl))
    (z0 (A (171,163,422) (List.mem_of_getElem? (i := 74) rfl)))
    (N (429,421,171,8) (List.mem_of_getElem? (i := 76) rfl))
    (A (175,167,429) (List.mem_of_getElem? (i := 78) rfl))
    (N (430,422,175,7) (List.mem_of_getElem? (i := 77) rfl))
  have g3 := g_eq (z0 (A (164,156,414) (List.mem_of_getElem? (i := 67) rfl)))
    (N (423,409,164,16) (List.mem_of_getElem? (i := 70) rfl))
    (A (168,158,423) (List.mem_of_getElem? (i := 71) rfl))
    (N (424,414,168,12) (List.mem_of_getElem? (i := 71) rfl))
    (z0 (A (172,164,424) (List.mem_of_getElem? (i := 75) rfl)))
    (N (431,423,172,8) (List.mem_of_getElem? (i := 78) rfl))
    (A (176,168,431) (List.mem_of_getElem? (i := 79) rfl))
    (N (432,424,176,7) (List.mem_of_getElem? (i := 79) rfl))
  have g4 := g_eq (z0 (A (177,169,428) (List.mem_of_getElem? (i := 80) rfl)))
    (N (433,431,177,16) (List.mem_of_getElem? (i := 80) rfl))
    (A (181,175,433) (List.mem_of_getElem? (i := 84) rfl))
    (N (434,428,181,12) (List.mem_of_getElem? (i := 81) rfl))
    (z0 (A (185,177,434) (List.mem_of_getElem? (i := 88) rfl)))
    (N (441,433,185,8) (List.mem_of_getElem? (i := 88) rfl))
    (A (189,181,441) (List.mem_of_getElem? (i := 92) rfl))
    (N (442,434,189,7) (List.mem_of_getElem? (i := 89) rfl))
  have g5 := g_eq (z0 (A (178,170,430) (List.mem_of_getElem? (i := 81) rfl)))
    (N (435,425,178,16) (List.mem_of_getElem? (i := 82) rfl))
    (A (182,176,435) (List.mem_of_getElem? (i := 85) rfl))
    (N (436,430,182,12) (List.mem_of_getElem? (i := 83) rfl))
    (zw (A (331,178,63) (List.mem_of_getElem? (i := 234) rfl)) w0 (A (186,331,436) (List.mem_of_getElem? (i := 89) rfl)))
    (N (443,435,186,8) (List.mem_of_getElem? (i := 90) rfl))
    (A (190,182,443) (List.mem_of_getElem? (i := 93) rfl))
    (N (444,436,190,7) (List.mem_of_getElem? (i := 91) rfl))
  have g6 := g_eq (z0 (A (179,171,432) (List.mem_of_getElem? (i := 82) rfl)))
    (N (437,427,179,16) (List.mem_of_getElem? (i := 84) rfl))
    (A (183,173,437) (List.mem_of_getElem? (i := 86) rfl))
    (N (438,432,183,12) (List.mem_of_getElem? (i := 85) rfl))
    (z0 (A (187,179,438) (List.mem_of_getElem? (i := 90) rfl)))
    (N (445,437,187,8) (List.mem_of_getElem? (i := 92) rfl))
    (A (191,183,445) (List.mem_of_getElem? (i := 94) rfl))
    (N (446,438,191,7) (List.mem_of_getElem? (i := 93) rfl))
  have g7 := g_eq (z0 (A (180,172,426) (List.mem_of_getElem? (i := 83) rfl)))
    (N (439,429,180,16) (List.mem_of_getElem? (i := 86) rfl))
    (A (184,174,439) (List.mem_of_getElem? (i := 87) rfl))
    (N (440,426,184,12) (List.mem_of_getElem? (i := 87) rfl))
    (z0 (A (188,180,440) (List.mem_of_getElem? (i := 91) rfl)))
    (N (447,439,188,8) (List.mem_of_getElem? (i := 94) rfl))
    (A (192,184,447) (List.mem_of_getElem? (i := 95) rfl))
    (N (448,440,192,7) (List.mem_of_getElem? (i := 95) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r3 : rnd ⟨v 185, v 186, v 187, v 188, v 448, v 442, v 444, v 446, v 191, v 192, v 189, v 190, v 443, v 445, v 447, v 441⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, m, 0, 0, 0, 0, 0, 0⟩ =
    ⟨v 217, v 218, v 219, v 220, v 480, v 474, v 476, v 478, v 223, v 224, v 221, v 222, v 475, v 477, v 479, v 473⟩ := by
  have g0 := g_eq (z0 (A (193,185,448) (List.mem_of_getElem? (i := 96) rfl)))
    (N (449,443,193,16) (List.mem_of_getElem? (i := 96) rfl))
    (A (197,191,449) (List.mem_of_getElem? (i := 100) rfl))
    (N (450,448,197,12) (List.mem_of_getElem? (i := 97) rfl))
    (z0 (A (201,193,450) (List.mem_of_getElem? (i := 104) rfl)))
    (N (457,449,201,8) (List.mem_of_getElem? (i := 104) rfl))
    (A (205,197,457) (List.mem_of_getElem? (i := 108) rfl))
    (N (458,450,205,7) (List.mem_of_getElem? (i := 105) rfl))
  have g1 := g_eq (z0 (A (194,186,442) (List.mem_of_getElem? (i := 97) rfl)))
    (N (451,445,194,16) (List.mem_of_getElem? (i := 98) rfl))
    (A (198,192,451) (List.mem_of_getElem? (i := 101) rfl))
    (N (452,442,198,12) (List.mem_of_getElem? (i := 99) rfl))
    (z0 (A (202,194,452) (List.mem_of_getElem? (i := 105) rfl)))
    (N (459,451,202,8) (List.mem_of_getElem? (i := 106) rfl))
    (A (206,198,459) (List.mem_of_getElem? (i := 109) rfl))
    (N (460,452,206,7) (List.mem_of_getElem? (i := 107) rfl))
  have g2 := g_eq (z0 (A (195,187,444) (List.mem_of_getElem? (i := 98) rfl)))
    (N (453,447,195,16) (List.mem_of_getElem? (i := 100) rfl))
    (A (199,189,453) (List.mem_of_getElem? (i := 102) rfl))
    (N (454,444,199,12) (List.mem_of_getElem? (i := 101) rfl))
    (z0 (A (203,195,454) (List.mem_of_getElem? (i := 106) rfl)))
    (N (461,453,203,8) (List.mem_of_getElem? (i := 108) rfl))
    (A (207,199,461) (List.mem_of_getElem? (i := 110) rfl))
    (N (462,454,207,7) (List.mem_of_getElem? (i := 109) rfl))
  have g3 := g_eq (z0 (A (196,188,446) (List.mem_of_getElem? (i := 99) rfl)))
    (N (455,441,196,16) (List.mem_of_getElem? (i := 102) rfl))
    (A (200,190,455) (List.mem_of_getElem? (i := 103) rfl))
    (N (456,446,200,12) (List.mem_of_getElem? (i := 103) rfl))
    (z0 (A (204,196,456) (List.mem_of_getElem? (i := 107) rfl)))
    (N (463,455,204,8) (List.mem_of_getElem? (i := 110) rfl))
    (A (208,200,463) (List.mem_of_getElem? (i := 111) rfl))
    (N (464,456,208,7) (List.mem_of_getElem? (i := 111) rfl))
  have g4 := g_eq (z0 (A (209,201,460) (List.mem_of_getElem? (i := 112) rfl)))
    (N (465,463,209,16) (List.mem_of_getElem? (i := 112) rfl))
    (A (213,207,465) (List.mem_of_getElem? (i := 116) rfl))
    (N (466,460,213,12) (List.mem_of_getElem? (i := 113) rfl))
    (zw (A (332,209,64) (List.mem_of_getElem? (i := 235) rfl)) w1 (A (217,332,466) (List.mem_of_getElem? (i := 120) rfl)))
    (N (473,465,217,8) (List.mem_of_getElem? (i := 120) rfl))
    (A (221,213,473) (List.mem_of_getElem? (i := 124) rfl))
    (N (474,466,221,7) (List.mem_of_getElem? (i := 121) rfl))
  have g5 := g_eq (z0 (A (210,202,462) (List.mem_of_getElem? (i := 113) rfl)))
    (N (467,457,210,16) (List.mem_of_getElem? (i := 114) rfl))
    (A (214,208,467) (List.mem_of_getElem? (i := 117) rfl))
    (N (468,462,214,12) (List.mem_of_getElem? (i := 115) rfl))
    (z0 (A (218,210,468) (List.mem_of_getElem? (i := 121) rfl)))
    (N (475,467,218,8) (List.mem_of_getElem? (i := 122) rfl))
    (A (222,214,475) (List.mem_of_getElem? (i := 125) rfl))
    (N (476,468,222,7) (List.mem_of_getElem? (i := 123) rfl))
  have g6 := g_eq (z0 (A (211,203,464) (List.mem_of_getElem? (i := 114) rfl)))
    (N (469,459,211,16) (List.mem_of_getElem? (i := 116) rfl))
    (A (215,205,469) (List.mem_of_getElem? (i := 118) rfl))
    (N (470,464,215,12) (List.mem_of_getElem? (i := 117) rfl))
    (z0 (A (219,211,470) (List.mem_of_getElem? (i := 122) rfl)))
    (N (477,469,219,8) (List.mem_of_getElem? (i := 124) rfl))
    (A (223,215,477) (List.mem_of_getElem? (i := 126) rfl))
    (N (478,470,223,7) (List.mem_of_getElem? (i := 125) rfl))
  have g7 := g_eq (z0 (A (212,204,458) (List.mem_of_getElem? (i := 115) rfl)))
    (N (471,461,212,16) (List.mem_of_getElem? (i := 118) rfl))
    (A (216,206,471) (List.mem_of_getElem? (i := 119) rfl))
    (N (472,458,216,12) (List.mem_of_getElem? (i := 119) rfl))
    (z0 (A (220,212,472) (List.mem_of_getElem? (i := 123) rfl)))
    (N (479,471,220,8) (List.mem_of_getElem? (i := 126) rfl))
    (A (224,216,479) (List.mem_of_getElem? (i := 127) rfl))
    (N (480,472,224,7) (List.mem_of_getElem? (i := 127) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r4 : rnd ⟨v 217, v 218, v 219, v 220, v 480, v 474, v 476, v 478, v 223, v 224, v 221, v 222, v 475, v 477, v 479, v 473⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m, 0, 0, 0⟩ =
    ⟨v 249, v 250, v 251, v 252, v 512, v 506, v 508, v 510, v 255, v 256, v 253, v 254, v 507, v 509, v 511, v 505⟩ := by
  have g0 := g_eq (z0 (A (225,217,480) (List.mem_of_getElem? (i := 128) rfl)))
    (N (481,475,225,16) (List.mem_of_getElem? (i := 128) rfl))
    (A (229,223,481) (List.mem_of_getElem? (i := 132) rfl))
    (N (482,480,229,12) (List.mem_of_getElem? (i := 129) rfl))
    (z0 (A (233,225,482) (List.mem_of_getElem? (i := 136) rfl)))
    (N (489,481,233,8) (List.mem_of_getElem? (i := 136) rfl))
    (A (237,229,489) (List.mem_of_getElem? (i := 140) rfl))
    (N (490,482,237,7) (List.mem_of_getElem? (i := 137) rfl))
  have g1 := g_eq (z0 (A (226,218,474) (List.mem_of_getElem? (i := 129) rfl)))
    (N (483,477,226,16) (List.mem_of_getElem? (i := 130) rfl))
    (A (230,224,483) (List.mem_of_getElem? (i := 133) rfl))
    (N (484,474,230,12) (List.mem_of_getElem? (i := 131) rfl))
    (z0 (A (234,226,484) (List.mem_of_getElem? (i := 137) rfl)))
    (N (491,483,234,8) (List.mem_of_getElem? (i := 138) rfl))
    (A (238,230,491) (List.mem_of_getElem? (i := 141) rfl))
    (N (492,484,238,7) (List.mem_of_getElem? (i := 139) rfl))
  have g2 := g_eq (z0 (A (227,219,476) (List.mem_of_getElem? (i := 130) rfl)))
    (N (485,479,227,16) (List.mem_of_getElem? (i := 132) rfl))
    (A (231,221,485) (List.mem_of_getElem? (i := 134) rfl))
    (N (486,476,231,12) (List.mem_of_getElem? (i := 133) rfl))
    (z0 (A (235,227,486) (List.mem_of_getElem? (i := 138) rfl)))
    (N (493,485,235,8) (List.mem_of_getElem? (i := 140) rfl))
    (A (239,231,493) (List.mem_of_getElem? (i := 142) rfl))
    (N (494,486,239,7) (List.mem_of_getElem? (i := 141) rfl))
  have g3 := g_eq (z0 (A (228,220,478) (List.mem_of_getElem? (i := 131) rfl)))
    (N (487,473,228,16) (List.mem_of_getElem? (i := 134) rfl))
    (A (232,222,487) (List.mem_of_getElem? (i := 135) rfl))
    (N (488,478,232,12) (List.mem_of_getElem? (i := 135) rfl))
    (z0 (A (236,228,488) (List.mem_of_getElem? (i := 139) rfl)))
    (N (495,487,236,8) (List.mem_of_getElem? (i := 142) rfl))
    (A (240,232,495) (List.mem_of_getElem? (i := 143) rfl))
    (N (496,488,240,7) (List.mem_of_getElem? (i := 143) rfl))
  have g4 := g_eq (z0 (A (241,233,492) (List.mem_of_getElem? (i := 144) rfl)))
    (N (497,495,241,16) (List.mem_of_getElem? (i := 144) rfl))
    (A (245,239,497) (List.mem_of_getElem? (i := 148) rfl))
    (N (498,492,245,12) (List.mem_of_getElem? (i := 145) rfl))
    (z0 (A (249,241,498) (List.mem_of_getElem? (i := 152) rfl)))
    (N (505,497,249,8) (List.mem_of_getElem? (i := 152) rfl))
    (A (253,245,505) (List.mem_of_getElem? (i := 156) rfl))
    (N (506,498,253,7) (List.mem_of_getElem? (i := 153) rfl))
  have g5 := g_eq (z0 (A (242,234,494) (List.mem_of_getElem? (i := 145) rfl)))
    (N (499,489,242,16) (List.mem_of_getElem? (i := 146) rfl))
    (A (246,240,499) (List.mem_of_getElem? (i := 149) rfl))
    (N (500,494,246,12) (List.mem_of_getElem? (i := 147) rfl))
    (z0 (A (250,242,500) (List.mem_of_getElem? (i := 153) rfl)))
    (N (507,499,250,8) (List.mem_of_getElem? (i := 154) rfl))
    (A (254,246,507) (List.mem_of_getElem? (i := 157) rfl))
    (N (508,500,254,7) (List.mem_of_getElem? (i := 155) rfl))
  have g6 := g_eq (zw (A (333,235,63) (List.mem_of_getElem? (i := 236) rfl)) w0 (A (243,333,496) (List.mem_of_getElem? (i := 146) rfl)))
    (N (501,491,243,16) (List.mem_of_getElem? (i := 148) rfl))
    (A (247,237,501) (List.mem_of_getElem? (i := 150) rfl))
    (N (502,496,247,12) (List.mem_of_getElem? (i := 149) rfl))
    (z0 (A (251,243,502) (List.mem_of_getElem? (i := 154) rfl)))
    (N (509,501,251,8) (List.mem_of_getElem? (i := 156) rfl))
    (A (255,247,509) (List.mem_of_getElem? (i := 158) rfl))
    (N (510,502,255,7) (List.mem_of_getElem? (i := 157) rfl))
  have g7 := g_eq (z0 (A (244,236,490) (List.mem_of_getElem? (i := 147) rfl)))
    (N (503,493,244,16) (List.mem_of_getElem? (i := 150) rfl))
    (A (248,238,503) (List.mem_of_getElem? (i := 151) rfl))
    (N (504,490,248,12) (List.mem_of_getElem? (i := 151) rfl))
    (z0 (A (252,244,504) (List.mem_of_getElem? (i := 155) rfl)))
    (N (511,503,252,8) (List.mem_of_getElem? (i := 158) rfl))
    (A (256,248,511) (List.mem_of_getElem? (i := 159) rfl))
    (N (512,504,256,7) (List.mem_of_getElem? (i := 159) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r5 : rnd ⟨v 249, v 250, v 251, v 252, v 512, v 506, v 508, v 510, v 255, v 256, v 253, v 254, v 507, v 509, v 511, v 505⟩ ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m, 0, 0, 0, 0, 0⟩ =
    ⟨v 281, v 282, v 283, v 284, v 544, v 538, v 540, v 542, v 287, v 288, v 285, v 286, v 539, v 541, v 543, v 537⟩ := by
  have g0 := g_eq (z0 (A (257,249,512) (List.mem_of_getElem? (i := 160) rfl)))
    (N (513,507,257,16) (List.mem_of_getElem? (i := 160) rfl))
    (A (261,255,513) (List.mem_of_getElem? (i := 164) rfl))
    (N (514,512,261,12) (List.mem_of_getElem? (i := 161) rfl))
    (z0 (A (265,257,514) (List.mem_of_getElem? (i := 168) rfl)))
    (N (521,513,265,8) (List.mem_of_getElem? (i := 168) rfl))
    (A (269,261,521) (List.mem_of_getElem? (i := 172) rfl))
    (N (522,514,269,7) (List.mem_of_getElem? (i := 169) rfl))
  have g1 := g_eq (z0 (A (258,250,506) (List.mem_of_getElem? (i := 161) rfl)))
    (N (515,509,258,16) (List.mem_of_getElem? (i := 162) rfl))
    (A (262,256,515) (List.mem_of_getElem? (i := 165) rfl))
    (N (516,506,262,12) (List.mem_of_getElem? (i := 163) rfl))
    (z0 (A (266,258,516) (List.mem_of_getElem? (i := 169) rfl)))
    (N (523,515,266,8) (List.mem_of_getElem? (i := 170) rfl))
    (A (270,262,523) (List.mem_of_getElem? (i := 173) rfl))
    (N (524,516,270,7) (List.mem_of_getElem? (i := 171) rfl))
  have g2 := g_eq (z0 (A (259,251,508) (List.mem_of_getElem? (i := 162) rfl)))
    (N (517,511,259,16) (List.mem_of_getElem? (i := 164) rfl))
    (A (263,253,517) (List.mem_of_getElem? (i := 166) rfl))
    (N (518,508,263,12) (List.mem_of_getElem? (i := 165) rfl))
    (z0 (A (267,259,518) (List.mem_of_getElem? (i := 170) rfl)))
    (N (525,517,267,8) (List.mem_of_getElem? (i := 172) rfl))
    (A (271,263,525) (List.mem_of_getElem? (i := 174) rfl))
    (N (526,518,271,7) (List.mem_of_getElem? (i := 173) rfl))
  have g3 := g_eq (z0 (A (260,252,510) (List.mem_of_getElem? (i := 163) rfl)))
    (N (519,505,260,16) (List.mem_of_getElem? (i := 166) rfl))
    (A (264,254,519) (List.mem_of_getElem? (i := 167) rfl))
    (N (520,510,264,12) (List.mem_of_getElem? (i := 167) rfl))
    (z0 (A (268,260,520) (List.mem_of_getElem? (i := 171) rfl)))
    (N (527,519,268,8) (List.mem_of_getElem? (i := 174) rfl))
    (A (272,264,527) (List.mem_of_getElem? (i := 175) rfl))
    (N (528,520,272,7) (List.mem_of_getElem? (i := 175) rfl))
  have g4 := g_eq (z0 (A (273,265,524) (List.mem_of_getElem? (i := 176) rfl)))
    (N (529,527,273,16) (List.mem_of_getElem? (i := 176) rfl))
    (A (277,271,529) (List.mem_of_getElem? (i := 180) rfl))
    (N (530,524,277,12) (List.mem_of_getElem? (i := 177) rfl))
    (z0 (A (281,273,530) (List.mem_of_getElem? (i := 184) rfl)))
    (N (537,529,281,8) (List.mem_of_getElem? (i := 184) rfl))
    (A (285,277,537) (List.mem_of_getElem? (i := 188) rfl))
    (N (538,530,285,7) (List.mem_of_getElem? (i := 185) rfl))
  have g5 := g_eq (zw (A (334,266,64) (List.mem_of_getElem? (i := 237) rfl)) w1 (A (274,334,526) (List.mem_of_getElem? (i := 177) rfl)))
    (N (531,521,274,16) (List.mem_of_getElem? (i := 178) rfl))
    (A (278,272,531) (List.mem_of_getElem? (i := 181) rfl))
    (N (532,526,278,12) (List.mem_of_getElem? (i := 179) rfl))
    (z0 (A (282,274,532) (List.mem_of_getElem? (i := 185) rfl)))
    (N (539,531,282,8) (List.mem_of_getElem? (i := 186) rfl))
    (A (286,278,539) (List.mem_of_getElem? (i := 189) rfl))
    (N (540,532,286,7) (List.mem_of_getElem? (i := 187) rfl))
  have g6 := g_eq (z0 (A (275,267,528) (List.mem_of_getElem? (i := 178) rfl)))
    (N (533,523,275,16) (List.mem_of_getElem? (i := 180) rfl))
    (A (279,269,533) (List.mem_of_getElem? (i := 182) rfl))
    (N (534,528,279,12) (List.mem_of_getElem? (i := 181) rfl))
    (z0 (A (283,275,534) (List.mem_of_getElem? (i := 186) rfl)))
    (N (541,533,283,8) (List.mem_of_getElem? (i := 188) rfl))
    (A (287,279,541) (List.mem_of_getElem? (i := 190) rfl))
    (N (542,534,287,7) (List.mem_of_getElem? (i := 189) rfl))
  have g7 := g_eq (z0 (A (276,268,522) (List.mem_of_getElem? (i := 179) rfl)))
    (N (535,525,276,16) (List.mem_of_getElem? (i := 182) rfl))
    (A (280,270,535) (List.mem_of_getElem? (i := 183) rfl))
    (N (536,522,280,12) (List.mem_of_getElem? (i := 183) rfl))
    (z0 (A (284,276,536) (List.mem_of_getElem? (i := 187) rfl)))
    (N (543,535,284,8) (List.mem_of_getElem? (i := 190) rfl))
    (A (288,280,543) (List.mem_of_getElem? (i := 191) rfl))
    (N (544,536,288,7) (List.mem_of_getElem? (i := 191) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r6 : rnd ⟨v 281, v 282, v 283, v 284, v 544, v 538, v 540, v 542, v 287, v 288, v 285, v 286, v 539, v 541, v 543, v 537⟩ ⟨0, 0, 0, m, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
    ⟨v 313, v 314, v 315, v 316, v 576, v 570, v 572, v 574, v 319, v 320, v 317, v 318, v 571, v 573, v 575, v 569⟩ := by
  have g0 := g_eq (z0 (A (289,281,544) (List.mem_of_getElem? (i := 192) rfl)))
    (N (545,539,289,16) (List.mem_of_getElem? (i := 192) rfl))
    (A (293,287,545) (List.mem_of_getElem? (i := 196) rfl))
    (N (546,544,293,12) (List.mem_of_getElem? (i := 193) rfl))
    (z0 (A (297,289,546) (List.mem_of_getElem? (i := 200) rfl)))
    (N (553,545,297,8) (List.mem_of_getElem? (i := 200) rfl))
    (A (301,293,553) (List.mem_of_getElem? (i := 204) rfl))
    (N (554,546,301,7) (List.mem_of_getElem? (i := 201) rfl))
  have g1 := g_eq (z0 (A (290,282,538) (List.mem_of_getElem? (i := 193) rfl)))
    (N (547,541,290,16) (List.mem_of_getElem? (i := 194) rfl))
    (A (294,288,547) (List.mem_of_getElem? (i := 197) rfl))
    (N (548,538,294,12) (List.mem_of_getElem? (i := 195) rfl))
    (zw (A (335,290,63) (List.mem_of_getElem? (i := 238) rfl)) w0 (A (298,335,548) (List.mem_of_getElem? (i := 201) rfl)))
    (N (555,547,298,8) (List.mem_of_getElem? (i := 202) rfl))
    (A (302,294,555) (List.mem_of_getElem? (i := 205) rfl))
    (N (556,548,302,7) (List.mem_of_getElem? (i := 203) rfl))
  have g2 := g_eq (z0 (A (291,283,540) (List.mem_of_getElem? (i := 194) rfl)))
    (N (549,543,291,16) (List.mem_of_getElem? (i := 196) rfl))
    (A (295,285,549) (List.mem_of_getElem? (i := 198) rfl))
    (N (550,540,295,12) (List.mem_of_getElem? (i := 197) rfl))
    (z0 (A (299,291,550) (List.mem_of_getElem? (i := 202) rfl)))
    (N (557,549,299,8) (List.mem_of_getElem? (i := 204) rfl))
    (A (303,295,557) (List.mem_of_getElem? (i := 206) rfl))
    (N (558,550,303,7) (List.mem_of_getElem? (i := 205) rfl))
  have g3 := g_eq (z0 (A (292,284,542) (List.mem_of_getElem? (i := 195) rfl)))
    (N (551,537,292,16) (List.mem_of_getElem? (i := 198) rfl))
    (A (296,286,551) (List.mem_of_getElem? (i := 199) rfl))
    (N (552,542,296,12) (List.mem_of_getElem? (i := 199) rfl))
    (z0 (A (300,292,552) (List.mem_of_getElem? (i := 203) rfl)))
    (N (559,551,300,8) (List.mem_of_getElem? (i := 206) rfl))
    (A (304,296,559) (List.mem_of_getElem? (i := 207) rfl))
    (N (560,552,304,7) (List.mem_of_getElem? (i := 207) rfl))
  have g4 := g_eq (z0 (A (305,297,556) (List.mem_of_getElem? (i := 208) rfl)))
    (N (561,559,305,16) (List.mem_of_getElem? (i := 208) rfl))
    (A (309,303,561) (List.mem_of_getElem? (i := 212) rfl))
    (N (562,556,309,12) (List.mem_of_getElem? (i := 209) rfl))
    (z0 (A (313,305,562) (List.mem_of_getElem? (i := 216) rfl)))
    (N (569,561,313,8) (List.mem_of_getElem? (i := 216) rfl))
    (A (317,309,569) (List.mem_of_getElem? (i := 220) rfl))
    (N (570,562,317,7) (List.mem_of_getElem? (i := 217) rfl))
  have g5 := g_eq (z0 (A (306,298,558) (List.mem_of_getElem? (i := 209) rfl)))
    (N (563,553,306,16) (List.mem_of_getElem? (i := 210) rfl))
    (A (310,304,563) (List.mem_of_getElem? (i := 213) rfl))
    (N (564,558,310,12) (List.mem_of_getElem? (i := 211) rfl))
    (z0 (A (314,306,564) (List.mem_of_getElem? (i := 217) rfl)))
    (N (571,563,314,8) (List.mem_of_getElem? (i := 218) rfl))
    (A (318,310,571) (List.mem_of_getElem? (i := 221) rfl))
    (N (572,564,318,7) (List.mem_of_getElem? (i := 219) rfl))
  have g6 := g_eq (z0 (A (307,299,560) (List.mem_of_getElem? (i := 210) rfl)))
    (N (565,555,307,16) (List.mem_of_getElem? (i := 212) rfl))
    (A (311,301,565) (List.mem_of_getElem? (i := 214) rfl))
    (N (566,560,311,12) (List.mem_of_getElem? (i := 213) rfl))
    (z0 (A (315,307,566) (List.mem_of_getElem? (i := 218) rfl)))
    (N (573,565,315,8) (List.mem_of_getElem? (i := 220) rfl))
    (A (319,311,573) (List.mem_of_getElem? (i := 222) rfl))
    (N (574,566,319,7) (List.mem_of_getElem? (i := 221) rfl))
  have g7 := g_eq (z0 (A (308,300,554) (List.mem_of_getElem? (i := 211) rfl)))
    (N (567,557,308,16) (List.mem_of_getElem? (i := 214) rfl))
    (A (312,302,567) (List.mem_of_getElem? (i := 215) rfl))
    (N (568,554,312,12) (List.mem_of_getElem? (i := 215) rfl))
    (z0 (A (316,308,568) (List.mem_of_getElem? (i := 219) rfl)))
    (N (575,567,316,8) (List.mem_of_getElem? (i := 222) rfl))
    (A (320,312,575) (List.mem_of_getElem? (i := 223) rfl))
    (N (576,568,320,7) (List.mem_of_getElem? (i := 223) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem all7 : rnds 7 ⟨v 89, v 90, v 91, v 92, v 85, v 86, v 87, v 88, v 95, v 96, v 93, v 94, v 81, v 82, v 83, v 84⟩ ⟨m, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
    ⟨v 313, v 314, v 315, v 316, v 576, v 570, v 572, v 574, v 319, v 320, v 317, v 318, v 571, v 573, v 575, v 569⟩ := by
  simp only [rnds, prm, r0 N A w0 w1, r1 N A w0 w1, r2 N A w0 w1, r3 N A w0 w1, r4 N A w0 w1, r5 N A w0 w1, r6 N A w0 w1]
end
theorem fin_rot {s b t u d z : UInt32} (z0 : z = 0) (a : t = z + b) (n : u = ror (d ^^^ t) (.ofNat 16)) (e : s = z + u) :
    ror s 16 = b ^^^ d := by
  subst z0; rw [UInt32.zero_add] at a e; rw [e, n, a, UInt32.xor_comm]; exact ror2 _
theorem tag_ok (T : Nat → U) (w : U) (hw : w.toNat < 2^32) (H : Adds T) (d0 : T 280 = 0) (d1 : T 281 = 0x0000000a00000020)
    (i0 : T 286 = 0xA54FF53A3C6EF372) (i1 : T 287 = 0xBB67AE856A09E667) (ww : T 271 = w ^^^ w <<< 32)
    (g0 : T 240 = T 396 ^^^ T 399) (g1 : T 241 = T 397 ^^^ T 398)
    (g2 : T 242 = ((T 402 &&& 0x0000ffff0000ffff) <<< 16) ^^^ ((T 402 &&& 0xffff0000ffff0000) >>> 16))
    (g3 : T 243 = ((T 403 &&& 0x0000ffff0000ffff) <<< 16) ^^^ ((T 403 &&& 0xffff0000ffff0000) >>> 16)) :
    (⟨T 240, T 241, T 242, T 243⟩ : W4) = finB ⟨T 284, T 285, T 282, T 283⟩ w := by
  obtain ⟨v, z, hv, N, B⟩ := H
  have A : ∀ e ∈ adds, v e.1 = v e.2.1 + v e.2.2 := fun e m => (B e m).eq
  have l271 : lo (T 271) = v 63 := (hv 62 (by omega)).symm; have h271 : hi (T 271) = v 64 := (hv 63 (by omega)).symm
  have l280 : lo (T 280) = v 81 := (hv 80 (by omega)).symm; have h280 : hi (T 280) = v 82 := (hv 81 (by omega)).symm
  have l281 : lo (T 281) = v 83 := (hv 82 (by omega)).symm; have h281 : hi (T 281) = v 84 := (hv 83 (by omega)).symm
  have l282 : lo (T 282) = v 85 := (hv 84 (by omega)).symm; have h282 : hi (T 282) = v 86 := (hv 85 (by omega)).symm
  have l283 : lo (T 283) = v 87 := (hv 86 (by omega)).symm; have h283 : hi (T 283) = v 88 := (hv 87 (by omega)).symm
  have l284 : lo (T 284) = v 89 := (hv 88 (by omega)).symm; have h284 : hi (T 284) = v 90 := (hv 89 (by omega)).symm
  have l285 : lo (T 285) = v 91 := (hv 90 (by omega)).symm; have h285 : hi (T 285) = v 92 := (hv 91 (by omega)).symm
  have l286 : lo (T 286) = v 93 := (hv 92 (by omega)).symm; have h286 : hi (T 286) = v 94 := (hv 93 (by omega)).symm
  have l287 : lo (T 287) = v 95 := (hv 94 (by omega)).symm; have h287 : hi (T 287) = v 96 := (hv 95 (by omega)).symm
  have l396 : lo (T 396) = v 313 := (hv 312 (by omega)).symm; have h396 : hi (T 396) = v 314 := (hv 313 (by omega)).symm
  have l397 : lo (T 397) = v 315 := (hv 314 (by omega)).symm; have h397 : hi (T 397) = v 316 := (hv 315 (by omega)).symm
  have l398 : lo (T 398) = v 317 := (hv 316 (by omega)).symm; have h398 : hi (T 398) = v 318 := (hv 317 (by omega)).symm
  have l399 : lo (T 399) = v 319 := (hv 318 (by omega)).symm; have h399 : hi (T 399) = v 320 := (hv 319 (by omega)).symm
  have l402 : lo (T 402) = v 325 := (hv 324 (by omega)).symm; have h402 : hi (T 402) = v 326 := (hv 325 (by omega)).symm
  have l403 : lo (T 403) = v 327 := (hv 326 (by omega)).symm; have h403 : hi (T 403) = v 328 := (hv 327 (by omega)).symm
  have f0 : ror (v 325) 16 = v 576 ^^^ v 571 := fin_rot z (A (321,0,576) (List.mem_of_getElem? (i := 224) rfl)) (N (577,571,321,16) (List.mem_of_getElem? (i := 224) rfl)) (A (325,0,577) (List.mem_of_getElem? (i := 228) rfl))
  have f1 : ror (v 326) 16 = v 570 ^^^ v 573 := fin_rot z (A (322,0,570) (List.mem_of_getElem? (i := 225) rfl)) (N (578,573,322,16) (List.mem_of_getElem? (i := 225) rfl)) (A (326,0,578) (List.mem_of_getElem? (i := 229) rfl))
  have f2 : ror (v 327) 16 = v 572 ^^^ v 575 := fin_rot z (A (323,0,572) (List.mem_of_getElem? (i := 226) rfl)) (N (579,575,323,16) (List.mem_of_getElem? (i := 226) rfl)) (A (327,0,579) (List.mem_of_getElem? (i := 230) rfl))
  have f3 : ror (v 328) 16 = v 574 ^^^ v 569 := fin_rot z (A (324,0,574) (List.mem_of_getElem? (i := 227) rfl)) (N (580,569,324,16) (List.mem_of_getElem? (i := 227) rfl)) (A (328,0,580) (List.mem_of_getElem? (i := 231) rfl))
  have e := all7 (m := lo w) N A (by rw [← l271, ww, lo_ww]) (by rw [← h271, ww, hi_ww, hi_zero hw, UInt32.zero_xor])
  have s : un ⟨T 284, T 285, T 282, T 283⟩ ⟨IV.a, IV.b, 0, lf 32 10⟩ = ⟨v 89, v 90, v 91, v 92, v 85, v 86, v 87, v 88, v 95, v 96, v 93, v 94, v 81, v 82, v 83, v 84⟩ := by
    rw [show (⟨IV.a, IV.b, 0, lf 32 10⟩ : W4) = ⟨T 287, T 286, T 280, T 281⟩ by rw [d0, d1, i0, i1]; rfl]
    simp only [un, l280, h280, l281, h281, l282, h282, l283, h283, l284, h284, l285, h285, l286, h286, l287, h287]
  have u : un ⟨w, 0, 0, 0⟩ W4.z = ⟨lo w, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by simp only [un, hi_zero hw]; rfl
  rw [finB, cmp, s, u, e, g0, g1, g2, g3, pk_rot, pk_rot, pk_xor (T 396), pk_xor (T 397)]
  simp only [l396, h396, l397, h397, l398, h398, l399, h399, l402, h402, l403, h403, f0, f1, f2, f3]
end LedgerRules.ChainCircuits.ChildWeights
#print axioms LedgerRules.ChainCircuits.ChildWeights.tag_ok
