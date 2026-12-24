ENTRY(_start)
SECTIONS {
 . = 0x08000000;
 .text : { *(.text*) *(.rodata*) . = ALIGN(64); etx = .; *(.bidv) *(.dig) }
 . = 0x20000000;
 .data : { *(.tx) *(.data*) }
 .bss : { *(.bss*) *(COMMON) }
 /DISCARD/ : { *(.ARM.exidx*) }
}
