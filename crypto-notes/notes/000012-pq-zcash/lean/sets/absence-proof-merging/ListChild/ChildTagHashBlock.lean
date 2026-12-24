import LedgerRules.QuadSlotBytes
/-! The tag rows of the hidden child (adders and rotations) compute dgB, the last block of the chain hash. -/
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LedgerRules.ChainCircuits.ChildRowRelation
open ByteBridge
def half (T : Nat → U) (h : Nat) : UInt32 := if h % 2 = 0 then lo (T (240 + h/2)) else hi (T (240 + h/2))
def adds : List (Nat × Nat × Nat) := [
  (97,353,85),(98,354,86),(99,355,87),(100,356,88),(101,95,481),(102,96,483),(103,93,485),(104,94,487),(105,357,482),(106,358,484),(107,359,486),(108,360,488),
  (109,101,489),(110,102,491),(111,103,493),(112,104,495),(113,361,492),(114,362,494),(115,363,496),(116,364,490),(117,111,497),(118,112,499),(119,109,501),(120,110,503),
  (121,365,498),(122,366,500),(123,367,502),(124,368,504),(125,117,505),(126,118,507),(127,119,509),(128,120,511),(129,369,512),(130,370,506),(131,371,508),(132,372,510),
  (133,127,513),(134,128,515),(135,125,517),(136,126,519),(137,373,514),(138,374,516),(139,375,518),(140,376,520),(141,133,521),(142,134,523),(143,135,525),(144,136,527),
  (145,377,524),(146,378,526),(147,379,528),(148,380,522),(149,143,529),(150,144,531),(151,141,533),(152,142,535),(153,381,530),(154,382,532),(155,383,534),(156,384,536),
  (157,149,537),(158,150,539),(159,151,541),(160,152,543),(161,385,544),(162,386,538),(163,387,540),(164,388,542),(165,159,545),(166,160,547),(167,157,549),(168,158,551),
  (169,389,546),(170,390,548),(171,391,550),(172,392,552),(173,165,553),(174,166,555),(175,167,557),(176,168,559),(177,393,556),(178,394,558),(179,395,560),(180,396,554),
  (181,175,561),(182,176,563),(183,173,565),(184,174,567),(185,397,562),(186,398,564),(187,399,566),(188,400,568),(189,181,569),(190,182,571),(191,183,573),(192,184,575),
  (193,401,576),(194,402,570),(195,403,572),(196,404,574),(197,191,577),(198,192,579),(199,189,581),(200,190,583),(201,405,578),(202,406,580),(203,407,582),(204,408,584),
  (205,197,585),(206,198,587),(207,199,589),(208,200,591),(209,409,588),(210,410,590),(211,411,592),(212,412,586),(213,207,593),(214,208,595),(215,205,597),(216,206,599),
  (217,413,594),(218,414,596),(219,415,598),(220,416,600),(221,213,601),(222,214,603),(223,215,605),(224,216,607),(225,417,608),(226,418,602),(227,419,604),(228,420,606),
  (229,223,609),(230,224,611),(231,221,613),(232,222,615),(233,421,610),(234,422,612),(235,423,614),(236,424,616),(237,229,617),(238,230,619),(239,231,621),(240,232,623),
  (241,425,620),(242,426,622),(243,427,624),(244,428,618),(245,239,625),(246,240,627),(247,237,629),(248,238,631),(249,429,626),(250,430,628),(251,431,630),(252,432,632),
  (253,245,633),(254,246,635),(255,247,637),(256,248,639),(257,433,640),(258,434,634),(259,435,636),(260,436,638),(261,255,641),(262,256,643),(263,253,645),(264,254,647),
  (265,437,642),(266,438,644),(267,439,646),(268,440,648),(269,261,649),(270,262,651),(271,263,653),(272,264,655),(273,441,652),(274,442,654),(275,443,656),(276,444,650),
  (277,271,657),(278,272,659),(279,269,661),(280,270,663),(281,445,658),(282,446,660),(283,447,662),(284,448,664),(285,277,665),(286,278,667),(287,279,669),(288,280,671),
  (289,449,672),(290,450,666),(291,451,668),(292,452,670),(293,287,673),(294,288,675),(295,285,677),(296,286,679),(297,453,674),(298,454,676),(299,455,678),(300,456,680),
  (301,293,681),(302,294,683),(303,295,685),(304,296,687),(305,457,684),(306,458,686),(307,459,688),(308,460,682),(309,303,689),(310,304,691),(311,301,693),(312,302,695),
  (313,461,690),(314,462,692),(315,463,694),(316,464,696),(317,309,697),(318,310,699),(319,311,701),(320,312,703),(321,0,704),(322,0,698),(323,0,700),(324,0,702),
  (325,0,705),(326,0,706),(327,0,707),(328,0,708)] ++ List.replicate 280 (0,0,0) ++ [
  (353,89,1),(354,90,3),(355,91,5),(356,92,7),(357,97,2),(358,98,4),(359,99,6),(360,100,8),(361,105,473),(362,106,475),(363,107,477),(364,108,479),
  (365,113,474),(366,114,476),(367,115,478),(368,116,480),(369,121,3),(370,122,4),(371,123,8),(372,124,5),(373,129,7),(374,130,475),(375,131,1),(376,132,478),
  (377,137,2),(378,138,477),(379,139,474),(380,140,480),(381,145,476),(382,146,6),(383,147,479),(384,148,473),(385,153,4),(386,154,475),(387,155,478),(388,156,8),
  (389,161,5),(390,162,477),(391,163,3),(392,164,479),(393,169,7),(394,170,474),(395,171,476),(396,172,473),(397,177,6),(398,178,1),(399,179,480),(400,180,2),
  (401,185,475),(402,186,477),(403,187,479),(404,188,478),(405,193,8),(406,194,474),(407,195,4),(408,196,480),(409,201,5),(410,202,476),(411,203,6),(412,204,2),
  (413,209,1),(414,210,3),(415,211,473),(416,212,7),(417,217,477),(418,218,474),(419,219,480),(420,220,479),(421,225,478),(422,226,476),(423,227,475),(424,228,473),
  (425,233,8),(426,234,6),(427,235,1),(428,236,7),(429,241,3),(430,242,4),(431,243,2),(432,244,5),(433,249,474),(434,250,476),(435,251,473),(436,252,480),
  (437,257,479),(438,258,6),(439,259,477),(440,260,2),(441,265,478),(442,266,1),(443,267,3),(444,268,5),(445,273,4),(446,274,475),(447,275,7),(448,276,8),
  (449,281,476),(450,282,6),(451,283,2),(452,284,473),(453,289,480),(454,290,1),(455,291,474),(456,292,7),(457,297,479),(458,298,3),(459,299,4),(460,300,8),
  (461,305,475),(462,306,477),(463,307,5),(464,308,478)]
def nodes : List (Nat × Nat × Nat × Nat) := [
  (481,81,97,16),(482,85,101,12),(483,82,98,16),(484,86,102,12),(485,83,99,16),(486,87,103,12),(487,84,100,16),(488,88,104,12),(489,481,105,8),(490,482,109,7),(491,483,106,8),(492,484,110,7),
  (493,485,107,8),(494,486,111,7),(495,487,108,8),(496,488,112,7),(497,495,113,16),(498,492,117,12),(499,489,114,16),(500,494,118,12),(501,491,115,16),(502,496,119,12),(503,493,116,16),(504,490,120,12),
  (505,497,121,8),(506,498,125,7),(507,499,122,8),(508,500,126,7),(509,501,123,8),(510,502,127,7),(511,503,124,8),(512,504,128,7),(513,507,129,16),(514,512,133,12),(515,509,130,16),(516,506,134,12),
  (517,511,131,16),(518,508,135,12),(519,505,132,16),(520,510,136,12),(521,513,137,8),(522,514,141,7),(523,515,138,8),(524,516,142,7),(525,517,139,8),(526,518,143,7),(527,519,140,8),(528,520,144,7),
  (529,527,145,16),(530,524,149,12),(531,521,146,16),(532,526,150,12),(533,523,147,16),(534,528,151,12),(535,525,148,16),(536,522,152,12),(537,529,153,8),(538,530,157,7),(539,531,154,8),(540,532,158,7),
  (541,533,155,8),(542,534,159,7),(543,535,156,8),(544,536,160,7),(545,539,161,16),(546,544,165,12),(547,541,162,16),(548,538,166,12),(549,543,163,16),(550,540,167,12),(551,537,164,16),(552,542,168,12),
  (553,545,169,8),(554,546,173,7),(555,547,170,8),(556,548,174,7),(557,549,171,8),(558,550,175,7),(559,551,172,8),(560,552,176,7),(561,559,177,16),(562,556,181,12),(563,553,178,16),(564,558,182,12),
  (565,555,179,16),(566,560,183,12),(567,557,180,16),(568,554,184,12),(569,561,185,8),(570,562,189,7),(571,563,186,8),(572,564,190,7),(573,565,187,8),(574,566,191,7),(575,567,188,8),(576,568,192,7),
  (577,571,193,16),(578,576,197,12),(579,573,194,16),(580,570,198,12),(581,575,195,16),(582,572,199,12),(583,569,196,16),(584,574,200,12),(585,577,201,8),(586,578,205,7),(587,579,202,8),(588,580,206,7),
  (589,581,203,8),(590,582,207,7),(591,583,204,8),(592,584,208,7),(593,591,209,16),(594,588,213,12),(595,585,210,16),(596,590,214,12),(597,587,211,16),(598,592,215,12),(599,589,212,16),(600,586,216,12),
  (601,593,217,8),(602,594,221,7),(603,595,218,8),(604,596,222,7),(605,597,219,8),(606,598,223,7),(607,599,220,8),(608,600,224,7),(609,603,225,16),(610,608,229,12),(611,605,226,16),(612,602,230,12),
  (613,607,227,16),(614,604,231,12),(615,601,228,16),(616,606,232,12),(617,609,233,8),(618,610,237,7),(619,611,234,8),(620,612,238,7),(621,613,235,8),(622,614,239,7),(623,615,236,8),(624,616,240,7),
  (625,623,241,16),(626,620,245,12),(627,617,242,16),(628,622,246,12),(629,619,243,16),(630,624,247,12),(631,621,244,16),(632,618,248,12),(633,625,249,8),(634,626,253,7),(635,627,250,8),(636,628,254,7),
  (637,629,251,8),(638,630,255,7),(639,631,252,8),(640,632,256,7),(641,635,257,16),(642,640,261,12),(643,637,258,16),(644,634,262,12),(645,639,259,16),(646,636,263,12),(647,633,260,16),(648,638,264,12),
  (649,641,265,8),(650,642,269,7),(651,643,266,8),(652,644,270,7),(653,645,267,8),(654,646,271,7),(655,647,268,8),(656,648,272,7),(657,655,273,16),(658,652,277,12),(659,649,274,16),(660,654,278,12),
  (661,651,275,16),(662,656,279,12),(663,653,276,16),(664,650,280,12),(665,657,281,8),(666,658,285,7),(667,659,282,8),(668,660,286,7),(669,661,283,8),(670,662,287,7),(671,663,284,8),(672,664,288,7),
  (673,667,289,16),(674,672,293,12),(675,669,290,16),(676,666,294,12),(677,671,291,16),(678,668,295,12),(679,665,292,16),(680,670,296,12),(681,673,297,8),(682,674,301,7),(683,675,298,8),(684,676,302,7),
  (685,677,299,8),(686,678,303,7),(687,679,300,8),(688,680,304,7),(689,687,305,16),(690,684,309,12),(691,681,306,16),(692,686,310,12),(693,683,307,16),(694,688,311,12),(695,685,308,16),(696,682,312,12),
  (697,689,313,8),(698,690,317,7),(699,691,314,8),(700,692,318,7),(701,693,315,8),(702,694,319,7),(703,695,316,8),(704,696,320,7),(705,699,321,16),(706,701,322,16),(707,703,323,16),(708,697,324,16)]
def AddRow (s p q : UInt32) : Prop := ((s ^^^ q) <<< 1 &&& (s ^^^ p) <<< 1) = (s ^^^ p ^^^ q) ^^^ (s ^^^ p ^^^ q) <<< 1
def Adds (T : Nat → U) : Prop := ∃ v : Nat → UInt32, v 0 = 0 ∧ (∀ h < 480, v (h+1) = half T h) ∧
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
variable {v : Nat → UInt32} (N : ∀ e ∈ nodes, v e.1 = ByteBridge.ror (v e.2.1 ^^^ v e.2.2.1) (.ofNat e.2.2.2))
  (A : ∀ e ∈ adds, v e.1 = v e.2.1 + v e.2.2)
include N A
set_option linter.unusedSectionVars false
theorem r0 : rnd ⟨v 89, v 90, v 91, v 92, v 85, v 86, v 87, v 88, v 95, v 96, v 93, v 94, v 81, v 82, v 83, v 84⟩ ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 473, v 474, v 475, v 476, v 477, v 478, v 479, v 480⟩ =
    ⟨v 121, v 122, v 123, v 124, v 512, v 506, v 508, v 510, v 127, v 128, v 125, v 126, v 507, v 509, v 511, v 505⟩ := by
  have g0 := g_eq (zw (A (353,89,1) (List.mem_of_getElem? (i := 512) rfl)) rfl (A (97,353,85) (List.mem_of_getElem? (i := 0) rfl)))
    (N (481,81,97,16) (List.mem_of_getElem? (i := 0) rfl))
    (A (101,95,481) (List.mem_of_getElem? (i := 4) rfl))
    (N (482,85,101,12) (List.mem_of_getElem? (i := 1) rfl))
    (zw (A (357,97,2) (List.mem_of_getElem? (i := 516) rfl)) rfl (A (105,357,482) (List.mem_of_getElem? (i := 8) rfl)))
    (N (489,481,105,8) (List.mem_of_getElem? (i := 8) rfl))
    (A (109,101,489) (List.mem_of_getElem? (i := 12) rfl))
    (N (490,482,109,7) (List.mem_of_getElem? (i := 9) rfl))
  have g1 := g_eq (zw (A (354,90,3) (List.mem_of_getElem? (i := 513) rfl)) rfl (A (98,354,86) (List.mem_of_getElem? (i := 1) rfl)))
    (N (483,82,98,16) (List.mem_of_getElem? (i := 2) rfl))
    (A (102,96,483) (List.mem_of_getElem? (i := 5) rfl))
    (N (484,86,102,12) (List.mem_of_getElem? (i := 3) rfl))
    (zw (A (358,98,4) (List.mem_of_getElem? (i := 517) rfl)) rfl (A (106,358,484) (List.mem_of_getElem? (i := 9) rfl)))
    (N (491,483,106,8) (List.mem_of_getElem? (i := 10) rfl))
    (A (110,102,491) (List.mem_of_getElem? (i := 13) rfl))
    (N (492,484,110,7) (List.mem_of_getElem? (i := 11) rfl))
  have g2 := g_eq (zw (A (355,91,5) (List.mem_of_getElem? (i := 514) rfl)) rfl (A (99,355,87) (List.mem_of_getElem? (i := 2) rfl)))
    (N (485,83,99,16) (List.mem_of_getElem? (i := 4) rfl))
    (A (103,93,485) (List.mem_of_getElem? (i := 6) rfl))
    (N (486,87,103,12) (List.mem_of_getElem? (i := 5) rfl))
    (zw (A (359,99,6) (List.mem_of_getElem? (i := 518) rfl)) rfl (A (107,359,486) (List.mem_of_getElem? (i := 10) rfl)))
    (N (493,485,107,8) (List.mem_of_getElem? (i := 12) rfl))
    (A (111,103,493) (List.mem_of_getElem? (i := 14) rfl))
    (N (494,486,111,7) (List.mem_of_getElem? (i := 13) rfl))
  have g3 := g_eq (zw (A (356,92,7) (List.mem_of_getElem? (i := 515) rfl)) rfl (A (100,356,88) (List.mem_of_getElem? (i := 3) rfl)))
    (N (487,84,100,16) (List.mem_of_getElem? (i := 6) rfl))
    (A (104,94,487) (List.mem_of_getElem? (i := 7) rfl))
    (N (488,88,104,12) (List.mem_of_getElem? (i := 7) rfl))
    (zw (A (360,100,8) (List.mem_of_getElem? (i := 519) rfl)) rfl (A (108,360,488) (List.mem_of_getElem? (i := 11) rfl)))
    (N (495,487,108,8) (List.mem_of_getElem? (i := 14) rfl))
    (A (112,104,495) (List.mem_of_getElem? (i := 15) rfl))
    (N (496,488,112,7) (List.mem_of_getElem? (i := 15) rfl))
  have g4 := g_eq (zw (A (361,105,473) (List.mem_of_getElem? (i := 520) rfl)) rfl (A (113,361,492) (List.mem_of_getElem? (i := 16) rfl)))
    (N (497,495,113,16) (List.mem_of_getElem? (i := 16) rfl))
    (A (117,111,497) (List.mem_of_getElem? (i := 20) rfl))
    (N (498,492,117,12) (List.mem_of_getElem? (i := 17) rfl))
    (zw (A (365,113,474) (List.mem_of_getElem? (i := 524) rfl)) rfl (A (121,365,498) (List.mem_of_getElem? (i := 24) rfl)))
    (N (505,497,121,8) (List.mem_of_getElem? (i := 24) rfl))
    (A (125,117,505) (List.mem_of_getElem? (i := 28) rfl))
    (N (506,498,125,7) (List.mem_of_getElem? (i := 25) rfl))
  have g5 := g_eq (zw (A (362,106,475) (List.mem_of_getElem? (i := 521) rfl)) rfl (A (114,362,494) (List.mem_of_getElem? (i := 17) rfl)))
    (N (499,489,114,16) (List.mem_of_getElem? (i := 18) rfl))
    (A (118,112,499) (List.mem_of_getElem? (i := 21) rfl))
    (N (500,494,118,12) (List.mem_of_getElem? (i := 19) rfl))
    (zw (A (366,114,476) (List.mem_of_getElem? (i := 525) rfl)) rfl (A (122,366,500) (List.mem_of_getElem? (i := 25) rfl)))
    (N (507,499,122,8) (List.mem_of_getElem? (i := 26) rfl))
    (A (126,118,507) (List.mem_of_getElem? (i := 29) rfl))
    (N (508,500,126,7) (List.mem_of_getElem? (i := 27) rfl))
  have g6 := g_eq (zw (A (363,107,477) (List.mem_of_getElem? (i := 522) rfl)) rfl (A (115,363,496) (List.mem_of_getElem? (i := 18) rfl)))
    (N (501,491,115,16) (List.mem_of_getElem? (i := 20) rfl))
    (A (119,109,501) (List.mem_of_getElem? (i := 22) rfl))
    (N (502,496,119,12) (List.mem_of_getElem? (i := 21) rfl))
    (zw (A (367,115,478) (List.mem_of_getElem? (i := 526) rfl)) rfl (A (123,367,502) (List.mem_of_getElem? (i := 26) rfl)))
    (N (509,501,123,8) (List.mem_of_getElem? (i := 28) rfl))
    (A (127,119,509) (List.mem_of_getElem? (i := 30) rfl))
    (N (510,502,127,7) (List.mem_of_getElem? (i := 29) rfl))
  have g7 := g_eq (zw (A (364,108,479) (List.mem_of_getElem? (i := 523) rfl)) rfl (A (116,364,490) (List.mem_of_getElem? (i := 19) rfl)))
    (N (503,493,116,16) (List.mem_of_getElem? (i := 22) rfl))
    (A (120,110,503) (List.mem_of_getElem? (i := 23) rfl))
    (N (504,490,120,12) (List.mem_of_getElem? (i := 23) rfl))
    (zw (A (368,116,480) (List.mem_of_getElem? (i := 527) rfl)) rfl (A (124,368,504) (List.mem_of_getElem? (i := 27) rfl)))
    (N (511,503,124,8) (List.mem_of_getElem? (i := 30) rfl))
    (A (128,120,511) (List.mem_of_getElem? (i := 31) rfl))
    (N (512,504,128,7) (List.mem_of_getElem? (i := 31) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r1 : rnd ⟨v 121, v 122, v 123, v 124, v 512, v 506, v 508, v 510, v 127, v 128, v 125, v 126, v 507, v 509, v 511, v 505⟩ ⟨v 3, v 7, v 4, v 475, v 8, v 1, v 5, v 478, v 2, v 476, v 477, v 6, v 474, v 479, v 480, v 473⟩ =
    ⟨v 153, v 154, v 155, v 156, v 544, v 538, v 540, v 542, v 159, v 160, v 157, v 158, v 539, v 541, v 543, v 537⟩ := by
  have g0 := g_eq (zw (A (369,121,3) (List.mem_of_getElem? (i := 528) rfl)) rfl (A (129,369,512) (List.mem_of_getElem? (i := 32) rfl)))
    (N (513,507,129,16) (List.mem_of_getElem? (i := 32) rfl))
    (A (133,127,513) (List.mem_of_getElem? (i := 36) rfl))
    (N (514,512,133,12) (List.mem_of_getElem? (i := 33) rfl))
    (zw (A (373,129,7) (List.mem_of_getElem? (i := 532) rfl)) rfl (A (137,373,514) (List.mem_of_getElem? (i := 40) rfl)))
    (N (521,513,137,8) (List.mem_of_getElem? (i := 40) rfl))
    (A (141,133,521) (List.mem_of_getElem? (i := 44) rfl))
    (N (522,514,141,7) (List.mem_of_getElem? (i := 41) rfl))
  have g1 := g_eq (zw (A (370,122,4) (List.mem_of_getElem? (i := 529) rfl)) rfl (A (130,370,506) (List.mem_of_getElem? (i := 33) rfl)))
    (N (515,509,130,16) (List.mem_of_getElem? (i := 34) rfl))
    (A (134,128,515) (List.mem_of_getElem? (i := 37) rfl))
    (N (516,506,134,12) (List.mem_of_getElem? (i := 35) rfl))
    (zw (A (374,130,475) (List.mem_of_getElem? (i := 533) rfl)) rfl (A (138,374,516) (List.mem_of_getElem? (i := 41) rfl)))
    (N (523,515,138,8) (List.mem_of_getElem? (i := 42) rfl))
    (A (142,134,523) (List.mem_of_getElem? (i := 45) rfl))
    (N (524,516,142,7) (List.mem_of_getElem? (i := 43) rfl))
  have g2 := g_eq (zw (A (371,123,8) (List.mem_of_getElem? (i := 530) rfl)) rfl (A (131,371,508) (List.mem_of_getElem? (i := 34) rfl)))
    (N (517,511,131,16) (List.mem_of_getElem? (i := 36) rfl))
    (A (135,125,517) (List.mem_of_getElem? (i := 38) rfl))
    (N (518,508,135,12) (List.mem_of_getElem? (i := 37) rfl))
    (zw (A (375,131,1) (List.mem_of_getElem? (i := 534) rfl)) rfl (A (139,375,518) (List.mem_of_getElem? (i := 42) rfl)))
    (N (525,517,139,8) (List.mem_of_getElem? (i := 44) rfl))
    (A (143,135,525) (List.mem_of_getElem? (i := 46) rfl))
    (N (526,518,143,7) (List.mem_of_getElem? (i := 45) rfl))
  have g3 := g_eq (zw (A (372,124,5) (List.mem_of_getElem? (i := 531) rfl)) rfl (A (132,372,510) (List.mem_of_getElem? (i := 35) rfl)))
    (N (519,505,132,16) (List.mem_of_getElem? (i := 38) rfl))
    (A (136,126,519) (List.mem_of_getElem? (i := 39) rfl))
    (N (520,510,136,12) (List.mem_of_getElem? (i := 39) rfl))
    (zw (A (376,132,478) (List.mem_of_getElem? (i := 535) rfl)) rfl (A (140,376,520) (List.mem_of_getElem? (i := 43) rfl)))
    (N (527,519,140,8) (List.mem_of_getElem? (i := 46) rfl))
    (A (144,136,527) (List.mem_of_getElem? (i := 47) rfl))
    (N (528,520,144,7) (List.mem_of_getElem? (i := 47) rfl))
  have g4 := g_eq (zw (A (377,137,2) (List.mem_of_getElem? (i := 536) rfl)) rfl (A (145,377,524) (List.mem_of_getElem? (i := 48) rfl)))
    (N (529,527,145,16) (List.mem_of_getElem? (i := 48) rfl))
    (A (149,143,529) (List.mem_of_getElem? (i := 52) rfl))
    (N (530,524,149,12) (List.mem_of_getElem? (i := 49) rfl))
    (zw (A (381,145,476) (List.mem_of_getElem? (i := 540) rfl)) rfl (A (153,381,530) (List.mem_of_getElem? (i := 56) rfl)))
    (N (537,529,153,8) (List.mem_of_getElem? (i := 56) rfl))
    (A (157,149,537) (List.mem_of_getElem? (i := 60) rfl))
    (N (538,530,157,7) (List.mem_of_getElem? (i := 57) rfl))
  have g5 := g_eq (zw (A (378,138,477) (List.mem_of_getElem? (i := 537) rfl)) rfl (A (146,378,526) (List.mem_of_getElem? (i := 49) rfl)))
    (N (531,521,146,16) (List.mem_of_getElem? (i := 50) rfl))
    (A (150,144,531) (List.mem_of_getElem? (i := 53) rfl))
    (N (532,526,150,12) (List.mem_of_getElem? (i := 51) rfl))
    (zw (A (382,146,6) (List.mem_of_getElem? (i := 541) rfl)) rfl (A (154,382,532) (List.mem_of_getElem? (i := 57) rfl)))
    (N (539,531,154,8) (List.mem_of_getElem? (i := 58) rfl))
    (A (158,150,539) (List.mem_of_getElem? (i := 61) rfl))
    (N (540,532,158,7) (List.mem_of_getElem? (i := 59) rfl))
  have g6 := g_eq (zw (A (379,139,474) (List.mem_of_getElem? (i := 538) rfl)) rfl (A (147,379,528) (List.mem_of_getElem? (i := 50) rfl)))
    (N (533,523,147,16) (List.mem_of_getElem? (i := 52) rfl))
    (A (151,141,533) (List.mem_of_getElem? (i := 54) rfl))
    (N (534,528,151,12) (List.mem_of_getElem? (i := 53) rfl))
    (zw (A (383,147,479) (List.mem_of_getElem? (i := 542) rfl)) rfl (A (155,383,534) (List.mem_of_getElem? (i := 58) rfl)))
    (N (541,533,155,8) (List.mem_of_getElem? (i := 60) rfl))
    (A (159,151,541) (List.mem_of_getElem? (i := 62) rfl))
    (N (542,534,159,7) (List.mem_of_getElem? (i := 61) rfl))
  have g7 := g_eq (zw (A (380,140,480) (List.mem_of_getElem? (i := 539) rfl)) rfl (A (148,380,522) (List.mem_of_getElem? (i := 51) rfl)))
    (N (535,525,148,16) (List.mem_of_getElem? (i := 54) rfl))
    (A (152,142,535) (List.mem_of_getElem? (i := 55) rfl))
    (N (536,522,152,12) (List.mem_of_getElem? (i := 55) rfl))
    (zw (A (384,148,473) (List.mem_of_getElem? (i := 543) rfl)) rfl (A (156,384,536) (List.mem_of_getElem? (i := 59) rfl)))
    (N (543,535,156,8) (List.mem_of_getElem? (i := 62) rfl))
    (A (160,152,543) (List.mem_of_getElem? (i := 63) rfl))
    (N (544,536,160,7) (List.mem_of_getElem? (i := 63) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r2 : rnd ⟨v 153, v 154, v 155, v 156, v 544, v 538, v 540, v 542, v 159, v 160, v 157, v 158, v 539, v 541, v 543, v 537⟩ ⟨v 4, v 5, v 475, v 477, v 478, v 3, v 8, v 479, v 7, v 6, v 474, v 1, v 476, v 480, v 473, v 2⟩ =
    ⟨v 185, v 186, v 187, v 188, v 576, v 570, v 572, v 574, v 191, v 192, v 189, v 190, v 571, v 573, v 575, v 569⟩ := by
  have g0 := g_eq (zw (A (385,153,4) (List.mem_of_getElem? (i := 544) rfl)) rfl (A (161,385,544) (List.mem_of_getElem? (i := 64) rfl)))
    (N (545,539,161,16) (List.mem_of_getElem? (i := 64) rfl))
    (A (165,159,545) (List.mem_of_getElem? (i := 68) rfl))
    (N (546,544,165,12) (List.mem_of_getElem? (i := 65) rfl))
    (zw (A (389,161,5) (List.mem_of_getElem? (i := 548) rfl)) rfl (A (169,389,546) (List.mem_of_getElem? (i := 72) rfl)))
    (N (553,545,169,8) (List.mem_of_getElem? (i := 72) rfl))
    (A (173,165,553) (List.mem_of_getElem? (i := 76) rfl))
    (N (554,546,173,7) (List.mem_of_getElem? (i := 73) rfl))
  have g1 := g_eq (zw (A (386,154,475) (List.mem_of_getElem? (i := 545) rfl)) rfl (A (162,386,538) (List.mem_of_getElem? (i := 65) rfl)))
    (N (547,541,162,16) (List.mem_of_getElem? (i := 66) rfl))
    (A (166,160,547) (List.mem_of_getElem? (i := 69) rfl))
    (N (548,538,166,12) (List.mem_of_getElem? (i := 67) rfl))
    (zw (A (390,162,477) (List.mem_of_getElem? (i := 549) rfl)) rfl (A (170,390,548) (List.mem_of_getElem? (i := 73) rfl)))
    (N (555,547,170,8) (List.mem_of_getElem? (i := 74) rfl))
    (A (174,166,555) (List.mem_of_getElem? (i := 77) rfl))
    (N (556,548,174,7) (List.mem_of_getElem? (i := 75) rfl))
  have g2 := g_eq (zw (A (387,155,478) (List.mem_of_getElem? (i := 546) rfl)) rfl (A (163,387,540) (List.mem_of_getElem? (i := 66) rfl)))
    (N (549,543,163,16) (List.mem_of_getElem? (i := 68) rfl))
    (A (167,157,549) (List.mem_of_getElem? (i := 70) rfl))
    (N (550,540,167,12) (List.mem_of_getElem? (i := 69) rfl))
    (zw (A (391,163,3) (List.mem_of_getElem? (i := 550) rfl)) rfl (A (171,391,550) (List.mem_of_getElem? (i := 74) rfl)))
    (N (557,549,171,8) (List.mem_of_getElem? (i := 76) rfl))
    (A (175,167,557) (List.mem_of_getElem? (i := 78) rfl))
    (N (558,550,175,7) (List.mem_of_getElem? (i := 77) rfl))
  have g3 := g_eq (zw (A (388,156,8) (List.mem_of_getElem? (i := 547) rfl)) rfl (A (164,388,542) (List.mem_of_getElem? (i := 67) rfl)))
    (N (551,537,164,16) (List.mem_of_getElem? (i := 70) rfl))
    (A (168,158,551) (List.mem_of_getElem? (i := 71) rfl))
    (N (552,542,168,12) (List.mem_of_getElem? (i := 71) rfl))
    (zw (A (392,164,479) (List.mem_of_getElem? (i := 551) rfl)) rfl (A (172,392,552) (List.mem_of_getElem? (i := 75) rfl)))
    (N (559,551,172,8) (List.mem_of_getElem? (i := 78) rfl))
    (A (176,168,559) (List.mem_of_getElem? (i := 79) rfl))
    (N (560,552,176,7) (List.mem_of_getElem? (i := 79) rfl))
  have g4 := g_eq (zw (A (393,169,7) (List.mem_of_getElem? (i := 552) rfl)) rfl (A (177,393,556) (List.mem_of_getElem? (i := 80) rfl)))
    (N (561,559,177,16) (List.mem_of_getElem? (i := 80) rfl))
    (A (181,175,561) (List.mem_of_getElem? (i := 84) rfl))
    (N (562,556,181,12) (List.mem_of_getElem? (i := 81) rfl))
    (zw (A (397,177,6) (List.mem_of_getElem? (i := 556) rfl)) rfl (A (185,397,562) (List.mem_of_getElem? (i := 88) rfl)))
    (N (569,561,185,8) (List.mem_of_getElem? (i := 88) rfl))
    (A (189,181,569) (List.mem_of_getElem? (i := 92) rfl))
    (N (570,562,189,7) (List.mem_of_getElem? (i := 89) rfl))
  have g5 := g_eq (zw (A (394,170,474) (List.mem_of_getElem? (i := 553) rfl)) rfl (A (178,394,558) (List.mem_of_getElem? (i := 81) rfl)))
    (N (563,553,178,16) (List.mem_of_getElem? (i := 82) rfl))
    (A (182,176,563) (List.mem_of_getElem? (i := 85) rfl))
    (N (564,558,182,12) (List.mem_of_getElem? (i := 83) rfl))
    (zw (A (398,178,1) (List.mem_of_getElem? (i := 557) rfl)) rfl (A (186,398,564) (List.mem_of_getElem? (i := 89) rfl)))
    (N (571,563,186,8) (List.mem_of_getElem? (i := 90) rfl))
    (A (190,182,571) (List.mem_of_getElem? (i := 93) rfl))
    (N (572,564,190,7) (List.mem_of_getElem? (i := 91) rfl))
  have g6 := g_eq (zw (A (395,171,476) (List.mem_of_getElem? (i := 554) rfl)) rfl (A (179,395,560) (List.mem_of_getElem? (i := 82) rfl)))
    (N (565,555,179,16) (List.mem_of_getElem? (i := 84) rfl))
    (A (183,173,565) (List.mem_of_getElem? (i := 86) rfl))
    (N (566,560,183,12) (List.mem_of_getElem? (i := 85) rfl))
    (zw (A (399,179,480) (List.mem_of_getElem? (i := 558) rfl)) rfl (A (187,399,566) (List.mem_of_getElem? (i := 90) rfl)))
    (N (573,565,187,8) (List.mem_of_getElem? (i := 92) rfl))
    (A (191,183,573) (List.mem_of_getElem? (i := 94) rfl))
    (N (574,566,191,7) (List.mem_of_getElem? (i := 93) rfl))
  have g7 := g_eq (zw (A (396,172,473) (List.mem_of_getElem? (i := 555) rfl)) rfl (A (180,396,554) (List.mem_of_getElem? (i := 83) rfl)))
    (N (567,557,180,16) (List.mem_of_getElem? (i := 86) rfl))
    (A (184,174,567) (List.mem_of_getElem? (i := 87) rfl))
    (N (568,554,184,12) (List.mem_of_getElem? (i := 87) rfl))
    (zw (A (400,180,2) (List.mem_of_getElem? (i := 559) rfl)) rfl (A (188,400,568) (List.mem_of_getElem? (i := 91) rfl)))
    (N (575,567,188,8) (List.mem_of_getElem? (i := 94) rfl))
    (A (192,184,575) (List.mem_of_getElem? (i := 95) rfl))
    (N (576,568,192,7) (List.mem_of_getElem? (i := 95) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r3 : rnd ⟨v 185, v 186, v 187, v 188, v 576, v 570, v 572, v 574, v 191, v 192, v 189, v 190, v 571, v 573, v 575, v 569⟩ ⟨v 475, v 8, v 477, v 474, v 479, v 4, v 478, v 480, v 5, v 1, v 476, v 3, v 6, v 473, v 2, v 7⟩ =
    ⟨v 217, v 218, v 219, v 220, v 608, v 602, v 604, v 606, v 223, v 224, v 221, v 222, v 603, v 605, v 607, v 601⟩ := by
  have g0 := g_eq (zw (A (401,185,475) (List.mem_of_getElem? (i := 560) rfl)) rfl (A (193,401,576) (List.mem_of_getElem? (i := 96) rfl)))
    (N (577,571,193,16) (List.mem_of_getElem? (i := 96) rfl))
    (A (197,191,577) (List.mem_of_getElem? (i := 100) rfl))
    (N (578,576,197,12) (List.mem_of_getElem? (i := 97) rfl))
    (zw (A (405,193,8) (List.mem_of_getElem? (i := 564) rfl)) rfl (A (201,405,578) (List.mem_of_getElem? (i := 104) rfl)))
    (N (585,577,201,8) (List.mem_of_getElem? (i := 104) rfl))
    (A (205,197,585) (List.mem_of_getElem? (i := 108) rfl))
    (N (586,578,205,7) (List.mem_of_getElem? (i := 105) rfl))
  have g1 := g_eq (zw (A (402,186,477) (List.mem_of_getElem? (i := 561) rfl)) rfl (A (194,402,570) (List.mem_of_getElem? (i := 97) rfl)))
    (N (579,573,194,16) (List.mem_of_getElem? (i := 98) rfl))
    (A (198,192,579) (List.mem_of_getElem? (i := 101) rfl))
    (N (580,570,198,12) (List.mem_of_getElem? (i := 99) rfl))
    (zw (A (406,194,474) (List.mem_of_getElem? (i := 565) rfl)) rfl (A (202,406,580) (List.mem_of_getElem? (i := 105) rfl)))
    (N (587,579,202,8) (List.mem_of_getElem? (i := 106) rfl))
    (A (206,198,587) (List.mem_of_getElem? (i := 109) rfl))
    (N (588,580,206,7) (List.mem_of_getElem? (i := 107) rfl))
  have g2 := g_eq (zw (A (403,187,479) (List.mem_of_getElem? (i := 562) rfl)) rfl (A (195,403,572) (List.mem_of_getElem? (i := 98) rfl)))
    (N (581,575,195,16) (List.mem_of_getElem? (i := 100) rfl))
    (A (199,189,581) (List.mem_of_getElem? (i := 102) rfl))
    (N (582,572,199,12) (List.mem_of_getElem? (i := 101) rfl))
    (zw (A (407,195,4) (List.mem_of_getElem? (i := 566) rfl)) rfl (A (203,407,582) (List.mem_of_getElem? (i := 106) rfl)))
    (N (589,581,203,8) (List.mem_of_getElem? (i := 108) rfl))
    (A (207,199,589) (List.mem_of_getElem? (i := 110) rfl))
    (N (590,582,207,7) (List.mem_of_getElem? (i := 109) rfl))
  have g3 := g_eq (zw (A (404,188,478) (List.mem_of_getElem? (i := 563) rfl)) rfl (A (196,404,574) (List.mem_of_getElem? (i := 99) rfl)))
    (N (583,569,196,16) (List.mem_of_getElem? (i := 102) rfl))
    (A (200,190,583) (List.mem_of_getElem? (i := 103) rfl))
    (N (584,574,200,12) (List.mem_of_getElem? (i := 103) rfl))
    (zw (A (408,196,480) (List.mem_of_getElem? (i := 567) rfl)) rfl (A (204,408,584) (List.mem_of_getElem? (i := 107) rfl)))
    (N (591,583,204,8) (List.mem_of_getElem? (i := 110) rfl))
    (A (208,200,591) (List.mem_of_getElem? (i := 111) rfl))
    (N (592,584,208,7) (List.mem_of_getElem? (i := 111) rfl))
  have g4 := g_eq (zw (A (409,201,5) (List.mem_of_getElem? (i := 568) rfl)) rfl (A (209,409,588) (List.mem_of_getElem? (i := 112) rfl)))
    (N (593,591,209,16) (List.mem_of_getElem? (i := 112) rfl))
    (A (213,207,593) (List.mem_of_getElem? (i := 116) rfl))
    (N (594,588,213,12) (List.mem_of_getElem? (i := 113) rfl))
    (zw (A (413,209,1) (List.mem_of_getElem? (i := 572) rfl)) rfl (A (217,413,594) (List.mem_of_getElem? (i := 120) rfl)))
    (N (601,593,217,8) (List.mem_of_getElem? (i := 120) rfl))
    (A (221,213,601) (List.mem_of_getElem? (i := 124) rfl))
    (N (602,594,221,7) (List.mem_of_getElem? (i := 121) rfl))
  have g5 := g_eq (zw (A (410,202,476) (List.mem_of_getElem? (i := 569) rfl)) rfl (A (210,410,590) (List.mem_of_getElem? (i := 113) rfl)))
    (N (595,585,210,16) (List.mem_of_getElem? (i := 114) rfl))
    (A (214,208,595) (List.mem_of_getElem? (i := 117) rfl))
    (N (596,590,214,12) (List.mem_of_getElem? (i := 115) rfl))
    (zw (A (414,210,3) (List.mem_of_getElem? (i := 573) rfl)) rfl (A (218,414,596) (List.mem_of_getElem? (i := 121) rfl)))
    (N (603,595,218,8) (List.mem_of_getElem? (i := 122) rfl))
    (A (222,214,603) (List.mem_of_getElem? (i := 125) rfl))
    (N (604,596,222,7) (List.mem_of_getElem? (i := 123) rfl))
  have g6 := g_eq (zw (A (411,203,6) (List.mem_of_getElem? (i := 570) rfl)) rfl (A (211,411,592) (List.mem_of_getElem? (i := 114) rfl)))
    (N (597,587,211,16) (List.mem_of_getElem? (i := 116) rfl))
    (A (215,205,597) (List.mem_of_getElem? (i := 118) rfl))
    (N (598,592,215,12) (List.mem_of_getElem? (i := 117) rfl))
    (zw (A (415,211,473) (List.mem_of_getElem? (i := 574) rfl)) rfl (A (219,415,598) (List.mem_of_getElem? (i := 122) rfl)))
    (N (605,597,219,8) (List.mem_of_getElem? (i := 124) rfl))
    (A (223,215,605) (List.mem_of_getElem? (i := 126) rfl))
    (N (606,598,223,7) (List.mem_of_getElem? (i := 125) rfl))
  have g7 := g_eq (zw (A (412,204,2) (List.mem_of_getElem? (i := 571) rfl)) rfl (A (212,412,586) (List.mem_of_getElem? (i := 115) rfl)))
    (N (599,589,212,16) (List.mem_of_getElem? (i := 118) rfl))
    (A (216,206,599) (List.mem_of_getElem? (i := 119) rfl))
    (N (600,586,216,12) (List.mem_of_getElem? (i := 119) rfl))
    (zw (A (416,212,7) (List.mem_of_getElem? (i := 575) rfl)) rfl (A (220,416,600) (List.mem_of_getElem? (i := 123) rfl)))
    (N (607,599,220,8) (List.mem_of_getElem? (i := 126) rfl))
    (A (224,216,607) (List.mem_of_getElem? (i := 127) rfl))
    (N (608,600,224,7) (List.mem_of_getElem? (i := 127) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r4 : rnd ⟨v 217, v 218, v 219, v 220, v 608, v 602, v 604, v 606, v 223, v 224, v 221, v 222, v 603, v 605, v 607, v 601⟩ ⟨v 477, v 478, v 474, v 476, v 480, v 475, v 479, v 473, v 8, v 3, v 6, v 4, v 1, v 2, v 7, v 5⟩ =
    ⟨v 249, v 250, v 251, v 252, v 640, v 634, v 636, v 638, v 255, v 256, v 253, v 254, v 635, v 637, v 639, v 633⟩ := by
  have g0 := g_eq (zw (A (417,217,477) (List.mem_of_getElem? (i := 576) rfl)) rfl (A (225,417,608) (List.mem_of_getElem? (i := 128) rfl)))
    (N (609,603,225,16) (List.mem_of_getElem? (i := 128) rfl))
    (A (229,223,609) (List.mem_of_getElem? (i := 132) rfl))
    (N (610,608,229,12) (List.mem_of_getElem? (i := 129) rfl))
    (zw (A (421,225,478) (List.mem_of_getElem? (i := 580) rfl)) rfl (A (233,421,610) (List.mem_of_getElem? (i := 136) rfl)))
    (N (617,609,233,8) (List.mem_of_getElem? (i := 136) rfl))
    (A (237,229,617) (List.mem_of_getElem? (i := 140) rfl))
    (N (618,610,237,7) (List.mem_of_getElem? (i := 137) rfl))
  have g1 := g_eq (zw (A (418,218,474) (List.mem_of_getElem? (i := 577) rfl)) rfl (A (226,418,602) (List.mem_of_getElem? (i := 129) rfl)))
    (N (611,605,226,16) (List.mem_of_getElem? (i := 130) rfl))
    (A (230,224,611) (List.mem_of_getElem? (i := 133) rfl))
    (N (612,602,230,12) (List.mem_of_getElem? (i := 131) rfl))
    (zw (A (422,226,476) (List.mem_of_getElem? (i := 581) rfl)) rfl (A (234,422,612) (List.mem_of_getElem? (i := 137) rfl)))
    (N (619,611,234,8) (List.mem_of_getElem? (i := 138) rfl))
    (A (238,230,619) (List.mem_of_getElem? (i := 141) rfl))
    (N (620,612,238,7) (List.mem_of_getElem? (i := 139) rfl))
  have g2 := g_eq (zw (A (419,219,480) (List.mem_of_getElem? (i := 578) rfl)) rfl (A (227,419,604) (List.mem_of_getElem? (i := 130) rfl)))
    (N (613,607,227,16) (List.mem_of_getElem? (i := 132) rfl))
    (A (231,221,613) (List.mem_of_getElem? (i := 134) rfl))
    (N (614,604,231,12) (List.mem_of_getElem? (i := 133) rfl))
    (zw (A (423,227,475) (List.mem_of_getElem? (i := 582) rfl)) rfl (A (235,423,614) (List.mem_of_getElem? (i := 138) rfl)))
    (N (621,613,235,8) (List.mem_of_getElem? (i := 140) rfl))
    (A (239,231,621) (List.mem_of_getElem? (i := 142) rfl))
    (N (622,614,239,7) (List.mem_of_getElem? (i := 141) rfl))
  have g3 := g_eq (zw (A (420,220,479) (List.mem_of_getElem? (i := 579) rfl)) rfl (A (228,420,606) (List.mem_of_getElem? (i := 131) rfl)))
    (N (615,601,228,16) (List.mem_of_getElem? (i := 134) rfl))
    (A (232,222,615) (List.mem_of_getElem? (i := 135) rfl))
    (N (616,606,232,12) (List.mem_of_getElem? (i := 135) rfl))
    (zw (A (424,228,473) (List.mem_of_getElem? (i := 583) rfl)) rfl (A (236,424,616) (List.mem_of_getElem? (i := 139) rfl)))
    (N (623,615,236,8) (List.mem_of_getElem? (i := 142) rfl))
    (A (240,232,623) (List.mem_of_getElem? (i := 143) rfl))
    (N (624,616,240,7) (List.mem_of_getElem? (i := 143) rfl))
  have g4 := g_eq (zw (A (425,233,8) (List.mem_of_getElem? (i := 584) rfl)) rfl (A (241,425,620) (List.mem_of_getElem? (i := 144) rfl)))
    (N (625,623,241,16) (List.mem_of_getElem? (i := 144) rfl))
    (A (245,239,625) (List.mem_of_getElem? (i := 148) rfl))
    (N (626,620,245,12) (List.mem_of_getElem? (i := 145) rfl))
    (zw (A (429,241,3) (List.mem_of_getElem? (i := 588) rfl)) rfl (A (249,429,626) (List.mem_of_getElem? (i := 152) rfl)))
    (N (633,625,249,8) (List.mem_of_getElem? (i := 152) rfl))
    (A (253,245,633) (List.mem_of_getElem? (i := 156) rfl))
    (N (634,626,253,7) (List.mem_of_getElem? (i := 153) rfl))
  have g5 := g_eq (zw (A (426,234,6) (List.mem_of_getElem? (i := 585) rfl)) rfl (A (242,426,622) (List.mem_of_getElem? (i := 145) rfl)))
    (N (627,617,242,16) (List.mem_of_getElem? (i := 146) rfl))
    (A (246,240,627) (List.mem_of_getElem? (i := 149) rfl))
    (N (628,622,246,12) (List.mem_of_getElem? (i := 147) rfl))
    (zw (A (430,242,4) (List.mem_of_getElem? (i := 589) rfl)) rfl (A (250,430,628) (List.mem_of_getElem? (i := 153) rfl)))
    (N (635,627,250,8) (List.mem_of_getElem? (i := 154) rfl))
    (A (254,246,635) (List.mem_of_getElem? (i := 157) rfl))
    (N (636,628,254,7) (List.mem_of_getElem? (i := 155) rfl))
  have g6 := g_eq (zw (A (427,235,1) (List.mem_of_getElem? (i := 586) rfl)) rfl (A (243,427,624) (List.mem_of_getElem? (i := 146) rfl)))
    (N (629,619,243,16) (List.mem_of_getElem? (i := 148) rfl))
    (A (247,237,629) (List.mem_of_getElem? (i := 150) rfl))
    (N (630,624,247,12) (List.mem_of_getElem? (i := 149) rfl))
    (zw (A (431,243,2) (List.mem_of_getElem? (i := 590) rfl)) rfl (A (251,431,630) (List.mem_of_getElem? (i := 154) rfl)))
    (N (637,629,251,8) (List.mem_of_getElem? (i := 156) rfl))
    (A (255,247,637) (List.mem_of_getElem? (i := 158) rfl))
    (N (638,630,255,7) (List.mem_of_getElem? (i := 157) rfl))
  have g7 := g_eq (zw (A (428,236,7) (List.mem_of_getElem? (i := 587) rfl)) rfl (A (244,428,618) (List.mem_of_getElem? (i := 147) rfl)))
    (N (631,621,244,16) (List.mem_of_getElem? (i := 150) rfl))
    (A (248,238,631) (List.mem_of_getElem? (i := 151) rfl))
    (N (632,618,248,12) (List.mem_of_getElem? (i := 151) rfl))
    (zw (A (432,244,5) (List.mem_of_getElem? (i := 591) rfl)) rfl (A (252,432,632) (List.mem_of_getElem? (i := 155) rfl)))
    (N (639,631,252,8) (List.mem_of_getElem? (i := 158) rfl))
    (A (256,248,639) (List.mem_of_getElem? (i := 159) rfl))
    (N (640,632,256,7) (List.mem_of_getElem? (i := 159) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r5 : rnd ⟨v 249, v 250, v 251, v 252, v 640, v 634, v 636, v 638, v 255, v 256, v 253, v 254, v 635, v 637, v 639, v 633⟩ ⟨v 474, v 479, v 476, v 6, v 473, v 477, v 480, v 2, v 478, v 4, v 1, v 475, v 3, v 7, v 5, v 8⟩ =
    ⟨v 281, v 282, v 283, v 284, v 672, v 666, v 668, v 670, v 287, v 288, v 285, v 286, v 667, v 669, v 671, v 665⟩ := by
  have g0 := g_eq (zw (A (433,249,474) (List.mem_of_getElem? (i := 592) rfl)) rfl (A (257,433,640) (List.mem_of_getElem? (i := 160) rfl)))
    (N (641,635,257,16) (List.mem_of_getElem? (i := 160) rfl))
    (A (261,255,641) (List.mem_of_getElem? (i := 164) rfl))
    (N (642,640,261,12) (List.mem_of_getElem? (i := 161) rfl))
    (zw (A (437,257,479) (List.mem_of_getElem? (i := 596) rfl)) rfl (A (265,437,642) (List.mem_of_getElem? (i := 168) rfl)))
    (N (649,641,265,8) (List.mem_of_getElem? (i := 168) rfl))
    (A (269,261,649) (List.mem_of_getElem? (i := 172) rfl))
    (N (650,642,269,7) (List.mem_of_getElem? (i := 169) rfl))
  have g1 := g_eq (zw (A (434,250,476) (List.mem_of_getElem? (i := 593) rfl)) rfl (A (258,434,634) (List.mem_of_getElem? (i := 161) rfl)))
    (N (643,637,258,16) (List.mem_of_getElem? (i := 162) rfl))
    (A (262,256,643) (List.mem_of_getElem? (i := 165) rfl))
    (N (644,634,262,12) (List.mem_of_getElem? (i := 163) rfl))
    (zw (A (438,258,6) (List.mem_of_getElem? (i := 597) rfl)) rfl (A (266,438,644) (List.mem_of_getElem? (i := 169) rfl)))
    (N (651,643,266,8) (List.mem_of_getElem? (i := 170) rfl))
    (A (270,262,651) (List.mem_of_getElem? (i := 173) rfl))
    (N (652,644,270,7) (List.mem_of_getElem? (i := 171) rfl))
  have g2 := g_eq (zw (A (435,251,473) (List.mem_of_getElem? (i := 594) rfl)) rfl (A (259,435,636) (List.mem_of_getElem? (i := 162) rfl)))
    (N (645,639,259,16) (List.mem_of_getElem? (i := 164) rfl))
    (A (263,253,645) (List.mem_of_getElem? (i := 166) rfl))
    (N (646,636,263,12) (List.mem_of_getElem? (i := 165) rfl))
    (zw (A (439,259,477) (List.mem_of_getElem? (i := 598) rfl)) rfl (A (267,439,646) (List.mem_of_getElem? (i := 170) rfl)))
    (N (653,645,267,8) (List.mem_of_getElem? (i := 172) rfl))
    (A (271,263,653) (List.mem_of_getElem? (i := 174) rfl))
    (N (654,646,271,7) (List.mem_of_getElem? (i := 173) rfl))
  have g3 := g_eq (zw (A (436,252,480) (List.mem_of_getElem? (i := 595) rfl)) rfl (A (260,436,638) (List.mem_of_getElem? (i := 163) rfl)))
    (N (647,633,260,16) (List.mem_of_getElem? (i := 166) rfl))
    (A (264,254,647) (List.mem_of_getElem? (i := 167) rfl))
    (N (648,638,264,12) (List.mem_of_getElem? (i := 167) rfl))
    (zw (A (440,260,2) (List.mem_of_getElem? (i := 599) rfl)) rfl (A (268,440,648) (List.mem_of_getElem? (i := 171) rfl)))
    (N (655,647,268,8) (List.mem_of_getElem? (i := 174) rfl))
    (A (272,264,655) (List.mem_of_getElem? (i := 175) rfl))
    (N (656,648,272,7) (List.mem_of_getElem? (i := 175) rfl))
  have g4 := g_eq (zw (A (441,265,478) (List.mem_of_getElem? (i := 600) rfl)) rfl (A (273,441,652) (List.mem_of_getElem? (i := 176) rfl)))
    (N (657,655,273,16) (List.mem_of_getElem? (i := 176) rfl))
    (A (277,271,657) (List.mem_of_getElem? (i := 180) rfl))
    (N (658,652,277,12) (List.mem_of_getElem? (i := 177) rfl))
    (zw (A (445,273,4) (List.mem_of_getElem? (i := 604) rfl)) rfl (A (281,445,658) (List.mem_of_getElem? (i := 184) rfl)))
    (N (665,657,281,8) (List.mem_of_getElem? (i := 184) rfl))
    (A (285,277,665) (List.mem_of_getElem? (i := 188) rfl))
    (N (666,658,285,7) (List.mem_of_getElem? (i := 185) rfl))
  have g5 := g_eq (zw (A (442,266,1) (List.mem_of_getElem? (i := 601) rfl)) rfl (A (274,442,654) (List.mem_of_getElem? (i := 177) rfl)))
    (N (659,649,274,16) (List.mem_of_getElem? (i := 178) rfl))
    (A (278,272,659) (List.mem_of_getElem? (i := 181) rfl))
    (N (660,654,278,12) (List.mem_of_getElem? (i := 179) rfl))
    (zw (A (446,274,475) (List.mem_of_getElem? (i := 605) rfl)) rfl (A (282,446,660) (List.mem_of_getElem? (i := 185) rfl)))
    (N (667,659,282,8) (List.mem_of_getElem? (i := 186) rfl))
    (A (286,278,667) (List.mem_of_getElem? (i := 189) rfl))
    (N (668,660,286,7) (List.mem_of_getElem? (i := 187) rfl))
  have g6 := g_eq (zw (A (443,267,3) (List.mem_of_getElem? (i := 602) rfl)) rfl (A (275,443,656) (List.mem_of_getElem? (i := 178) rfl)))
    (N (661,651,275,16) (List.mem_of_getElem? (i := 180) rfl))
    (A (279,269,661) (List.mem_of_getElem? (i := 182) rfl))
    (N (662,656,279,12) (List.mem_of_getElem? (i := 181) rfl))
    (zw (A (447,275,7) (List.mem_of_getElem? (i := 606) rfl)) rfl (A (283,447,662) (List.mem_of_getElem? (i := 186) rfl)))
    (N (669,661,283,8) (List.mem_of_getElem? (i := 188) rfl))
    (A (287,279,669) (List.mem_of_getElem? (i := 190) rfl))
    (N (670,662,287,7) (List.mem_of_getElem? (i := 189) rfl))
  have g7 := g_eq (zw (A (444,268,5) (List.mem_of_getElem? (i := 603) rfl)) rfl (A (276,444,650) (List.mem_of_getElem? (i := 179) rfl)))
    (N (663,653,276,16) (List.mem_of_getElem? (i := 182) rfl))
    (A (280,270,663) (List.mem_of_getElem? (i := 183) rfl))
    (N (664,650,280,12) (List.mem_of_getElem? (i := 183) rfl))
    (zw (A (448,276,8) (List.mem_of_getElem? (i := 607) rfl)) rfl (A (284,448,664) (List.mem_of_getElem? (i := 187) rfl)))
    (N (671,663,284,8) (List.mem_of_getElem? (i := 190) rfl))
    (A (288,280,671) (List.mem_of_getElem? (i := 191) rfl))
    (N (672,664,288,7) (List.mem_of_getElem? (i := 191) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem r6 : rnd ⟨v 281, v 282, v 283, v 284, v 672, v 666, v 668, v 670, v 287, v 288, v 285, v 286, v 667, v 669, v 671, v 665⟩ ⟨v 476, v 480, v 6, v 1, v 2, v 474, v 473, v 7, v 479, v 475, v 3, v 477, v 4, v 5, v 8, v 478⟩ =
    ⟨v 313, v 314, v 315, v 316, v 704, v 698, v 700, v 702, v 319, v 320, v 317, v 318, v 699, v 701, v 703, v 697⟩ := by
  have g0 := g_eq (zw (A (449,281,476) (List.mem_of_getElem? (i := 608) rfl)) rfl (A (289,449,672) (List.mem_of_getElem? (i := 192) rfl)))
    (N (673,667,289,16) (List.mem_of_getElem? (i := 192) rfl))
    (A (293,287,673) (List.mem_of_getElem? (i := 196) rfl))
    (N (674,672,293,12) (List.mem_of_getElem? (i := 193) rfl))
    (zw (A (453,289,480) (List.mem_of_getElem? (i := 612) rfl)) rfl (A (297,453,674) (List.mem_of_getElem? (i := 200) rfl)))
    (N (681,673,297,8) (List.mem_of_getElem? (i := 200) rfl))
    (A (301,293,681) (List.mem_of_getElem? (i := 204) rfl))
    (N (682,674,301,7) (List.mem_of_getElem? (i := 201) rfl))
  have g1 := g_eq (zw (A (450,282,6) (List.mem_of_getElem? (i := 609) rfl)) rfl (A (290,450,666) (List.mem_of_getElem? (i := 193) rfl)))
    (N (675,669,290,16) (List.mem_of_getElem? (i := 194) rfl))
    (A (294,288,675) (List.mem_of_getElem? (i := 197) rfl))
    (N (676,666,294,12) (List.mem_of_getElem? (i := 195) rfl))
    (zw (A (454,290,1) (List.mem_of_getElem? (i := 613) rfl)) rfl (A (298,454,676) (List.mem_of_getElem? (i := 201) rfl)))
    (N (683,675,298,8) (List.mem_of_getElem? (i := 202) rfl))
    (A (302,294,683) (List.mem_of_getElem? (i := 205) rfl))
    (N (684,676,302,7) (List.mem_of_getElem? (i := 203) rfl))
  have g2 := g_eq (zw (A (451,283,2) (List.mem_of_getElem? (i := 610) rfl)) rfl (A (291,451,668) (List.mem_of_getElem? (i := 194) rfl)))
    (N (677,671,291,16) (List.mem_of_getElem? (i := 196) rfl))
    (A (295,285,677) (List.mem_of_getElem? (i := 198) rfl))
    (N (678,668,295,12) (List.mem_of_getElem? (i := 197) rfl))
    (zw (A (455,291,474) (List.mem_of_getElem? (i := 614) rfl)) rfl (A (299,455,678) (List.mem_of_getElem? (i := 202) rfl)))
    (N (685,677,299,8) (List.mem_of_getElem? (i := 204) rfl))
    (A (303,295,685) (List.mem_of_getElem? (i := 206) rfl))
    (N (686,678,303,7) (List.mem_of_getElem? (i := 205) rfl))
  have g3 := g_eq (zw (A (452,284,473) (List.mem_of_getElem? (i := 611) rfl)) rfl (A (292,452,670) (List.mem_of_getElem? (i := 195) rfl)))
    (N (679,665,292,16) (List.mem_of_getElem? (i := 198) rfl))
    (A (296,286,679) (List.mem_of_getElem? (i := 199) rfl))
    (N (680,670,296,12) (List.mem_of_getElem? (i := 199) rfl))
    (zw (A (456,292,7) (List.mem_of_getElem? (i := 615) rfl)) rfl (A (300,456,680) (List.mem_of_getElem? (i := 203) rfl)))
    (N (687,679,300,8) (List.mem_of_getElem? (i := 206) rfl))
    (A (304,296,687) (List.mem_of_getElem? (i := 207) rfl))
    (N (688,680,304,7) (List.mem_of_getElem? (i := 207) rfl))
  have g4 := g_eq (zw (A (457,297,479) (List.mem_of_getElem? (i := 616) rfl)) rfl (A (305,457,684) (List.mem_of_getElem? (i := 208) rfl)))
    (N (689,687,305,16) (List.mem_of_getElem? (i := 208) rfl))
    (A (309,303,689) (List.mem_of_getElem? (i := 212) rfl))
    (N (690,684,309,12) (List.mem_of_getElem? (i := 209) rfl))
    (zw (A (461,305,475) (List.mem_of_getElem? (i := 620) rfl)) rfl (A (313,461,690) (List.mem_of_getElem? (i := 216) rfl)))
    (N (697,689,313,8) (List.mem_of_getElem? (i := 216) rfl))
    (A (317,309,697) (List.mem_of_getElem? (i := 220) rfl))
    (N (698,690,317,7) (List.mem_of_getElem? (i := 217) rfl))
  have g5 := g_eq (zw (A (458,298,3) (List.mem_of_getElem? (i := 617) rfl)) rfl (A (306,458,686) (List.mem_of_getElem? (i := 209) rfl)))
    (N (691,681,306,16) (List.mem_of_getElem? (i := 210) rfl))
    (A (310,304,691) (List.mem_of_getElem? (i := 213) rfl))
    (N (692,686,310,12) (List.mem_of_getElem? (i := 211) rfl))
    (zw (A (462,306,477) (List.mem_of_getElem? (i := 621) rfl)) rfl (A (314,462,692) (List.mem_of_getElem? (i := 217) rfl)))
    (N (699,691,314,8) (List.mem_of_getElem? (i := 218) rfl))
    (A (318,310,699) (List.mem_of_getElem? (i := 221) rfl))
    (N (700,692,318,7) (List.mem_of_getElem? (i := 219) rfl))
  have g6 := g_eq (zw (A (459,299,4) (List.mem_of_getElem? (i := 618) rfl)) rfl (A (307,459,688) (List.mem_of_getElem? (i := 210) rfl)))
    (N (693,683,307,16) (List.mem_of_getElem? (i := 212) rfl))
    (A (311,301,693) (List.mem_of_getElem? (i := 214) rfl))
    (N (694,688,311,12) (List.mem_of_getElem? (i := 213) rfl))
    (zw (A (463,307,5) (List.mem_of_getElem? (i := 622) rfl)) rfl (A (315,463,694) (List.mem_of_getElem? (i := 218) rfl)))
    (N (701,693,315,8) (List.mem_of_getElem? (i := 220) rfl))
    (A (319,311,701) (List.mem_of_getElem? (i := 222) rfl))
    (N (702,694,319,7) (List.mem_of_getElem? (i := 221) rfl))
  have g7 := g_eq (zw (A (460,300,8) (List.mem_of_getElem? (i := 619) rfl)) rfl (A (308,460,682) (List.mem_of_getElem? (i := 211) rfl)))
    (N (695,685,308,16) (List.mem_of_getElem? (i := 214) rfl))
    (A (312,302,695) (List.mem_of_getElem? (i := 215) rfl))
    (N (696,682,312,12) (List.mem_of_getElem? (i := 215) rfl))
    (zw (A (464,308,478) (List.mem_of_getElem? (i := 623) rfl)) rfl (A (316,464,696) (List.mem_of_getElem? (i := 219) rfl)))
    (N (703,695,316,8) (List.mem_of_getElem? (i := 222) rfl))
    (A (320,312,703) (List.mem_of_getElem? (i := 223) rfl))
    (N (704,696,320,7) (List.mem_of_getElem? (i := 223) rfl))
  simp only at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [rnd, g0, g1, g2, g3, g4, g5, g6, g7]
theorem all7 : rnds 7 ⟨v 89, v 90, v 91, v 92, v 85, v 86, v 87, v 88, v 95, v 96, v 93, v 94, v 81, v 82, v 83, v 84⟩ ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 473, v 474, v 475, v 476, v 477, v 478, v 479, v 480⟩ =
    ⟨v 313, v 314, v 315, v 316, v 704, v 698, v 700, v 702, v 319, v 320, v 317, v 318, v 699, v 701, v 703, v 697⟩ := by
  simp only [rnds, prm, r0 N A, r1 N A, r2 N A, r3 N A, r4 N A, r5 N A, r6 N A]
end
theorem fin_rot {s b t u d z : UInt32} (z0 : z = 0) (a : t = z + b) (n : u = ror (d ^^^ t) (.ofNat 16)) (e : s = z + u) :
    ror s 16 = b ^^^ d := by
  subst z0; rw [UInt32.zero_add] at a e; rw [e, n, a, UInt32.xor_comm]; exact ror2 _
/-- the last call of a plain hash of two blocks; k = the value after the first -/
def dgB (k g a : W4) : W4 := ByteBridge.cmp 0 (lf 64 10) k g a
theorem tag_ok (T : Nat → U) (H : Adds T) (d0 : T 280 = 0) (d1 : T 281 = 0x0000000a00000040)
    (i0 : T 286 = 0xA54FF53A3C6EF372) (i1 : T 287 = 0xBB67AE856A09E667)
    (g0 : T 404 = T 396 ^^^ T 399) (g1 : T 405 = T 397 ^^^ T 398)
    (g2 : T 406 = ((T 402 &&& 0x0000ffff0000ffff) <<< 16) ^^^ ((T 402 &&& 0xffff0000ffff0000) >>> 16))
    (g3 : T 407 = ((T 403 &&& 0x0000ffff0000ffff) <<< 16) ^^^ ((T 403 &&& 0xffff0000ffff0000) >>> 16)) :
    (⟨T 404, T 405, T 406, T 407⟩ : W4) = dgB ⟨T 284, T 285, T 282, T 283⟩ ⟨T 240, T 241, T 242, T 243⟩ ⟨T 476, T 477, T 478, T 479⟩ := by
  obtain ⟨v, z, hv, N, B⟩ := H
  have A : ∀ e ∈ adds, v e.1 = v e.2.1 + v e.2.2 := fun e m => (B e m).eq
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
  have f0 : ror (v 325) 16 = v 704 ^^^ v 699 := fin_rot z (A (321,0,704) (List.mem_of_getElem? (i := 224) rfl)) (N (705,699,321,16) (List.mem_of_getElem? (i := 224) rfl)) (A (325,0,705) (List.mem_of_getElem? (i := 228) rfl))
  have f1 : ror (v 326) 16 = v 698 ^^^ v 701 := fin_rot z (A (322,0,698) (List.mem_of_getElem? (i := 225) rfl)) (N (706,701,322,16) (List.mem_of_getElem? (i := 225) rfl)) (A (326,0,706) (List.mem_of_getElem? (i := 229) rfl))
  have f2 : ror (v 327) 16 = v 700 ^^^ v 703 := fin_rot z (A (323,0,700) (List.mem_of_getElem? (i := 226) rfl)) (N (707,703,323,16) (List.mem_of_getElem? (i := 226) rfl)) (A (327,0,707) (List.mem_of_getElem? (i := 230) rfl))
  have f3 : ror (v 328) 16 = v 702 ^^^ v 697 := fin_rot z (A (324,0,702) (List.mem_of_getElem? (i := 227) rfl)) (N (708,697,324,16) (List.mem_of_getElem? (i := 227) rfl)) (A (328,0,708) (List.mem_of_getElem? (i := 231) rfl))
  have e := all7 N A
  have l240 : lo (T 240) = v 1 := (hv 0 (by omega)).symm; have h240 : hi (T 240) = v 2 := (hv 1 (by omega)).symm
  have l241 : lo (T 241) = v 3 := (hv 2 (by omega)).symm; have h241 : hi (T 241) = v 4 := (hv 3 (by omega)).symm
  have l242 : lo (T 242) = v 5 := (hv 4 (by omega)).symm; have h242 : hi (T 242) = v 6 := (hv 5 (by omega)).symm
  have l243 : lo (T 243) = v 7 := (hv 6 (by omega)).symm; have h243 : hi (T 243) = v 8 := (hv 7 (by omega)).symm
  have l476 : lo (T 476) = v 473 := (hv 472 (by omega)).symm; have h476 : hi (T 476) = v 474 := (hv 473 (by omega)).symm
  have l477 : lo (T 477) = v 475 := (hv 474 (by omega)).symm; have h477 : hi (T 477) = v 476 := (hv 475 (by omega)).symm
  have l478 : lo (T 478) = v 477 := (hv 476 (by omega)).symm; have h478 : hi (T 478) = v 478 := (hv 477 (by omega)).symm
  have l479 : lo (T 479) = v 479 := (hv 478 (by omega)).symm; have h479 : hi (T 479) = v 480 := (hv 479 (by omega)).symm
  have s : un ⟨T 284, T 285, T 282, T 283⟩ ⟨IV.a, IV.b, 0, lf 64 10⟩ = ⟨v 89, v 90, v 91, v 92, v 85, v 86, v 87, v 88, v 95, v 96, v 93, v 94, v 81, v 82, v 83, v 84⟩ := by
    rw [show (⟨IV.a, IV.b, 0, lf 64 10⟩ : W4) = ⟨T 287, T 286, T 280, T 281⟩ by rw [d0, d1, i0, i1]; rfl]
    simp only [un, l280, h280, l281, h281, l282, h282, l283, h283, l284, h284, l285, h285, l286, h286, l287, h287]
  have u : un ⟨T 240, T 241, T 242, T 243⟩ ⟨T 476, T 477, T 478, T 479⟩ = ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 473, v 474, v 475, v 476, v 477, v 478, v 479, v 480⟩ := by simp only [un, l240, h240, l241, h241, l242, h242, l243, h243, l476, h476, l477, h477, l478, h478, l479, h479]
  rw [dgB, cmp, s, u, e, g0, g1, g2, g3, pk_rot, pk_rot, pk_xor (T 396), pk_xor (T 397)]
  simp only [l396, h396, l397, h397, l398, h398, l399, h399, l402, h402, l403, h403, f0, f1, f2, f3]
end LedgerRules.ChainCircuits.ChildRowRelation
#print axioms LedgerRules.ChainCircuits.ChildRowRelation.tag_ok
